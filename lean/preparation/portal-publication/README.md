# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Braun–Bruegge’s mixed-parity facet bound for three-path graphs

## Original statement

    For every integer $n\ge 3$ and all positive integers $x_1,x_2,x_3$ with $x_1+x_2+x_3=n+1$, suppose that at least one of the three lengths is even and at least one is odd. Then
    $$
    N\bigl(CB(x_1,x_2,x_3)\bigr)\le M(n).
    $$

## Source or original work

    Benjamin Braun and Kaitlin Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges. Fourth arXiv version, Section Five, page twenty, Conjecture Five dot Two.

## Definitions and assumptions

    For a graph $G$ with vertex set $V$ and edge set $E(G)$, let
    $$
    P_G=\operatorname{conv}\{\,\pm(e_u-e_v):\{u,v\}\in E(G)\,\},
    $$
    where $e_u$ are the standard basis vectors of $\mathbb R^V$. Let $N(G)$ be the number of facets of $P_G$ in its affine hull.
    
    The graph $CB(x_1,x_2,x_3)$ consists of three paths of lengths $x_1,x_2,x_3$ sharing two endpoints and otherwise vertex-disjoint. When two lengths are one, the repeated edge gives the same polytope as a single edge in its place. The facet count in this case is the count for the cycle of length $x_i+1$, where $x_i$ is the even length.
    
    For $n\ge 3$, write $k=\lfloor(n+1)/2\rfloor$ and set $B(t)=t\binom{t-1}{(t-1)/2}$ for positive odd $t$. The comparison value from the paper is
    $$
    M(n)=
    \begin{cases}
    B(k+1)B(k-1), & n\text{ odd},\ k\text{ even},\\
    B(k)^2, & n\text{ odd},\ k\text{ odd},\\
    2B(k+1)B(k-1), & n\text{ even},\ k\text{ even},\\
    2B(k)^2, & n\text{ even},\ k\text{ odd}.
    \end{cases}
    $$
