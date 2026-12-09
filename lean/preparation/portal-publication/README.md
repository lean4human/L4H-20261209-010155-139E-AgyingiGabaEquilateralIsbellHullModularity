# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Modularity of the equilateral three-point Isbell hull (Agyingi–Gaba, Problem 8.4)

## Original statement

    Is the specialization lattice $(Y,\le_q)$ of the Isbell hull of the unit equilateral three-point metric space modular? In other words, for every $a,b,c\in Y$ with $a\le_q c$, does
    $$a\vee(b\wedge c)=(a\vee b)\wedge c$$
    hold, with the join and meet taken in $(Y,\le_q)$?

## Source or original work

    Collins Amburo Agyingi and Yaé Ulrich Gaba, Smyth Completeness and Nonexpansive Iteration in q-Hyperconvex T₀-Quasi-Metric Spaces, arXiv:2611.32417v2 (2026). §8, Problem 8.4, first question, p. 18. The hull model is Lemma 5.1, pp. 10–11.

## Definitions and assumptions

    In the model of Lemma 5.1, $Y$ consists of the triples in the closed cube $[0,1]^3$ whose largest coordinate is attained at least twice. On $Y$ the distance is $q(g,h)=\max_{1\le i\le 3}\max\{h_i-g_i,0\}$. Thus $g\le_q h$ means $q(g,h)=0$, equivalently $h_i\le g_i$ for every $i$. For this order the meet is the coordinatewise maximum. For the join, let $m$ be the coordinatewise minimum. Its $i$-th coordinate is then capped at $\max_{j\ne i}m_j$.
