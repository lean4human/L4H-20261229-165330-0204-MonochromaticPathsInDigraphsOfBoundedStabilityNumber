# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Monochromatic paths in digraphs of bounded stability number

## Original statement

    For every positive integer $k$ and nonnegative integer $a$ there is a bound $n$ such that in every finite digraph with stability number at most $a$ and arcs colored from $k$ colors one can choose at most $n$ stable sets whose union can be reached from every vertex by a monochromatic directed path.

## Source or original work

    Nicolas Bousquet, William Lochet and Stéphan Thomassé explain the bounded stability extension just after the proof of Theorem 6. Reversing the arcs aligns their domination convention with the direction used in the Garden. The stable set definition and path conventions follow @Mapika in Open Math Agents. Paul Erdős posed the special case for tournaments.

## Definitions and assumptions

    The digraph is finite, with at most one arc per ordered pair. Opposite arcs may coexist. A stable set has no arc between distinct members. Loops are immaterial. Empty sets and unused colors are allowed. A vertex in the union may take a path of length zero. The endpoint and color may depend on the starting vertex. The stability number is the largest size of a stable set. The bound may depend on both the palette size and the stability limit.
