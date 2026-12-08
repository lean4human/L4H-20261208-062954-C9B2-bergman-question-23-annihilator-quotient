# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bergman’s Question 23 on the dimension of an annihilator quotient

## Original statement

    Let $F$ be a field, $R$ a commutative associative $F$-algebra (possibly without an identity), and $V\subseteq R$ a finite-dimensional $F$-subspace. For each positive integer $n$, define the subspace
    $$
    V^n=\operatorname{span}_F\{v_1\cdots v_n : v_1,\ldots,v_n\in V\}.
    $$
    For a subspace $W\subseteq R$, write
    $$
    \operatorname{Ann}_V(W)=\{x\in V : xw=0\text{ for every }w\in W\}.
    $$
    Must the inequality
    $$
    \dim_F\bigl(V/\operatorname{Ann}_V(V^n)\bigr)\leq \dim_F V^n
    $$
    hold for every such $F,R,V$ and every positive integer $n$?

## Source or original work

    George M. Bergman, Thoughts on Eggert’s Conjecture, §6, Question 23, equation (22), arXiv:1206.0326v2, p. 12. The annihilator is defined on p. 11 and Conventions 2 is on p. 2. Published in Contemporary Mathematics 609 (2014), pp. 1–17, DOI 10.1090/conm/609/12101.

## Definitions and assumptions

    The field $F$ has arbitrary characteristic. The multiplication of $R$ is $F$-bilinear, associative and commutative. The algebra may be infinite-dimensional and may have an identity. Only $V$ is assumed finite-dimensional. The exponent ranges over $n\in\mathbb{Z}_{>0}$, including $n=1$.
