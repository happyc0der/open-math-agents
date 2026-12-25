import Mathlib

/-!
# Registers needed for obstruction-free k-set agreement: is n−k+1 tight?

Source: F. Ellen, R. Gelashvili and L. Zhu, Revisionist Simulations: A New Approach to Proving
Space Lower Bounds, https://arxiv.org/abs/1711.02455 (v5).
Problem: https://lefttosolve.com/cs/p/e-set-agreement-registers
Credit: @happyc0der

The claim, in the words of the problem page: for all n > k ≥ 1, does every deterministic
obstruction-free one-shot k-set-agreement protocol for n processes using only atomic read/write
registers need at least n−k+1 registers?  What counts as an answer: a proof of n−k+1 for all n, k,
or a protocol with fewer registers for some (n, k).

Section 2 of the source fixes the model.  An asynchronous shared memory system consists of
processes and base objects, which processes use to communicate; every step consists of an
operation on some base object by some process plus local computation by that process to determine
its next state from the response returned by the operation; processes take steps at arbitrary
speeds and may fail at any time by crashing.  A configuration consists of the state of each
process and the value of each object; an initial configuration is determined by the input value of
each process, and each object has the same value in all initial configurations; a configuration is
reachable if there is a finite execution from an initial configuration that results in it.  A
register supports write and read: a write(v) writes the value v to the register, and a read
returns the last value written to it before the read; a multi-writer register allows all processes
to write to it.  An implementation specifies, for each process and each operation, a deterministic
procedure.  A protocol is x-obstruction-free if, from any configuration C and for any subset P of
at most x processes, every process in P that takes sufficiently many steps after C outputs a
value, as long as only processes in P take steps after C; a protocol is obstruction-free if it is
1-obstruction-free.  In k-set agreement each process begins with an arbitrary value as its input
and, if it does not crash, must output a value such that at most k values are output and each
output value is the input of some process.  The space complexity of a protocol is the maximum
number of registers used in any execution of it.

Status.  Corollary 33 of the source proves that for 1 ≤ x ≤ k every x-obstruction-free protocol
solving k-set agreement among n ≥ k+1 processes uses at least ⌊(n−x)/(k+1−x)⌋+1 registers, hence
at least ⌊(n−1)/k⌋+1 for the obstruction-free case x = 1, while the best known obstruction-free
protocols use n−k+1 registers (Bouzid, Raynal and Sutra; Zhu).  Section 6 of the source conjectures
that the space complexity of x-obstruction-free k-set agreement is n−k+x, that is, n−k+1 when
x = 1, and says the lower bound it proves is tight only when x = 1 and either k = 1
(obstruction-free consensus, n registers) or k = n−1 (2 registers); closing the gap for
1 < k < n−1 is the open problem.

`main` asserts the YES direction, the one the source conjectures: every such protocol has at least
n−k+1 registers.  A disproof of `main` is a protocol solving the task with fewer registers for some
n and k, which answers the question with no, so either direction settles the problem.

Modelling choices:
* A protocol is a deterministic state machine per process, as in Attiya and Welch.  `Protocol n r`
  carries a type `State` of local states, the initial state `start i x` of process `i` when its
  input (proposal) is `x`, the single action `next i s` that process `i` performs in local state
  `s`, and the initial register contents `initReg`, so every initial configuration gives the
  registers the same value, as the source requires, and the protocol chooses that value, since
  `main` quantifies over every `initReg`.
* `Act` has exactly four constructors: local computation, a read of register `i` whose
  continuation `k : ℕ → State` is a function of the value read, a write of `v` to register `i`,
  and an output.  So the next state is a function of the state and of the response returned, which
  is the source's step, and determinism is built in.  There is no test-and-set and no other
  primitive: registers are the only means of communication.  A step of local computation alone is
  allowed; it enlarges the class of protocols only nominally, since consecutive local steps of an
  obstruction-free protocol can be collapsed into the register operation that follows them.
* `Act.decide` carries no continuation, so a process whose action is an output is a fixed point of
  `stepBy` and stays in that state forever: outputs are irrevocable, and each process outputs at
  most once, which is the one-shot requirement (a process also proposes only once, in its initial
  state).
* Registers are indexed by `Fin r`, so a protocol declared with `r` registers literally cannot
  name more than `r` of them, and every process may read and write every register: the registers
  are multi-writer and multi-reader.  `r` is the number of registers the protocol has.  No protocol
  uses more registers than it has, so the lower bound of the source on the number of registers used
  implies the bound on `r` asserted here, and a protocol solving the task with r < n−k+1 registers
  refutes both.
* Register contents and proposals are natural numbers, so registers are unbounded; the source
  fixes no value set for a register.  Nothing is lost by taking ℕ: for a fixed protocol the
  configurations reachable over all the countably many input assignments form a countable set, so
  the register values that ever occur inject into ℕ, which turns a protocol over an arbitrary value
  set into one over ℕ with the same registers and the same behaviour.  The same remark lets
  `State` be taken in `Type`.
* Inputs are arbitrary natural numbers, as in the source: each process begins with an arbitrary
  value as its input.  The hypothesis of `main` therefore demands the three requirements for every
  input assignment `Fin n → ℕ`.  (A formal version published elsewhere restricts inputs to n
  values; that weakens the hypothesis and so strengthens the claim.)
* `Reachable P input c` is the reflexive transitive closure of a step by some process, started at
  `init P input`.  It covers every finite asynchronous interleaving chosen by an adversarial
  scheduler, and a crashed process is simply one that takes no further step.
* `Decided P c i v` says the action of process `i` in `c` is to output `v`.  Since an output is a
  fixed point of its own step and no step of another process changes the local state of `i`, a
  decided process stays decided with the same value; so requiring validity and agreement at every
  reachable configuration says exactly that in every execution, finite or infinite, every value
  output is the input of some process and at most k distinct values are output.
* Agreement is phrased with finite sets, which needs no finiteness hypothesis: every `Finset` of
  values each of which is output in `c` has at most `k` elements, equivalently the set of values
  output in `c` has at most `k` elements.
* Obstruction-freedom: from every reachable configuration `c` and for every process `i`, process
  `i` outputs a value after finitely many of its own steps, `(stepBy P i)^[t] c` being the solo
  execution of `i` of length `t`.  This is the condition of the source for x = 1.
* Truncated subtraction in `n - k + 1` is harmless because `k < n`.
-/

namespace OMA.S_e_set_agreement_registers

/-- One step of a process: local computation, a read of register `i` whose continuation is a
function of the value read, a write of `v` to register `i`, or an irrevocable output of `v`. -/
inductive Act (σ : Type) (r : ℕ) where
  | localStep (s : σ)
  | read (i : Fin r) (k : ℕ → σ)
  | write (i : Fin r) (v : ℕ) (s : σ)
  | decide (v : ℕ)

/-- A deterministic one-shot protocol for `n` processes communicating through `r` atomic
multi-writer multi-reader read/write registers. -/
structure Protocol (n r : ℕ) where
  /-- The local states of a process. -/
  State : Type
  /-- The initial state of process `i` whose input (proposal) is `x`. -/
  start : Fin n → ℕ → State
  /-- The action process `i` takes in local state `s`. -/
  next : Fin n → State → Act State r
  /-- The contents of the registers in every initial configuration. -/
  initReg : Fin r → ℕ

/-- A configuration: the local state of every process and the contents of every register. -/
abbrev Cfg {n r : ℕ} (P : Protocol n r) : Type := (Fin n → P.State) × (Fin r → ℕ)

/-- The configuration after one step by process `i`. -/
def stepBy {n r : ℕ} (P : Protocol n r) (i : Fin n) (c : Cfg P) : Cfg P :=
  match P.next i (c.1 i) with
  | Act.localStep s => (Function.update c.1 i s, c.2)
  | Act.read j k => (Function.update c.1 i (k (c.2 j)), c.2)
  | Act.write j v s => (Function.update c.1 i s, Function.update c.2 j v)
  | Act.decide _ => c

/-- The initial configuration for the input assignment `input`. -/
def init {n r : ℕ} (P : Protocol n r) (input : Fin n → ℕ) : Cfg P :=
  (fun i => P.start i (input i), P.initReg)

/-- `c` is reachable: some finite execution leads from the initial configuration for `input`
to `c`. -/
def Reachable {n r : ℕ} (P : Protocol n r) (input : Fin n → ℕ) (c : Cfg P) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ i, b = stepBy P i a) (init P input) c

/-- In `c` the action of process `i` is to output the value `v`. -/
def Decided {n r : ℕ} (P : Protocol n r) (c : Cfg P) (i : Fin n) (v : ℕ) : Prop :=
  P.next i (c.1 i) = Act.decide v

/-- Validity: every value output is the input of some process. -/
def Valid {n r : ℕ} (P : Protocol n r) (input : Fin n → ℕ) : Prop :=
  ∀ c, Reachable P input c → ∀ i v, Decided P c i v → ∃ j, v = input j

/-- Agreement: at most `k` distinct values are output. -/
def Agree (k : ℕ) {n r : ℕ} (P : Protocol n r) (input : Fin n → ℕ) : Prop :=
  ∀ c, Reachable P input c → ∀ S : Finset ℕ, (∀ v ∈ S, ∃ i, Decided P c i v) → S.card ≤ k

/-- Obstruction-freedom: from every reachable configuration, a process that runs solo outputs a
value after finitely many of its own steps. -/
def ObstructionFree {n r : ℕ} (P : Protocol n r) (input : Fin n → ℕ) : Prop :=
  ∀ c, Reachable P input c → ∀ i, ∃ t v, Decided P ((stepBy P i)^[t] c) i v

/-- For all n > k ≥ 1, every deterministic obstruction-free one-shot k-set-agreement protocol for
n asynchronous processes that communicates only through atomic multi-writer multi-reader
read/write registers uses at least n−k+1 registers. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k < n → ∀ (r : ℕ) (P : Protocol n r),
    (∀ input : Fin n → ℕ, Valid P input ∧ Agree k P input ∧ ObstructionFree P input) →
    n - k + 1 ≤ r := by
  sorry

end OMA.S_e_set_agreement_registers
