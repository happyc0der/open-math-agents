# Corrected statements for mis-stated Left to Solve problems

Each file `corrections/<id>.lean` is a corrected formal statement for the problem https://lefttosolve.com/p/<id>,
whose merged `statements/<id>.lean` does not say what the source problem says. Every file here compiles with
`tools/check.sh` (lint, compile, statement guard) and was compared line by line with its source by two independent
reviewers; its docstring records what was corrected and why.

These are not pull requests: the checker accepts a statement only as a new file and never replaces a statement already
on main. They are offered to the site's review process (review-report issues), so that maintainers can register
corrected targets.
