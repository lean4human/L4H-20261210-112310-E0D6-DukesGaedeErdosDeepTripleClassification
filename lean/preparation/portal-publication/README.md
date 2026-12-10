# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dukes–Gaede Erdős-Deep Triple Classification Conjecture

## Original statement

    For a positive integer $n$, write $\mathbb Z_n=\mathbb Z/n\mathbb Z$. For $u\in\mathbb Z_n$, let $|u|_n=\min(r,n-r)$, where $r$ is the representative of $u$ in $\{0,\ldots,n-1\}$. The cyclic distance between $x$ and $y$ is $|x-y|_n$.
    
    For lengths $k_1\ge k_2\ge k_3\ge3$, take three modular arithmetic progressions $A_i=a_i+\operatorname{AP}_n(g_i,k_i)$, where $\operatorname{AP}_n(g,k)=\{0,g,\ldots,(k-1)g\}$ and $|A_i|=k_i$. Assume $\gcd(n,g_1,g_2,g_3)=1$. Pool the cyclic distances of all unordered pairs of distinct points within each $A_i$, counting each progression's contribution separately, even when two progressions coincide. The family is **Erdős-deep** if, for some $m\ge1$, these distances have multiplicities $1,2,\ldots,m$, with each multiplicity attained by exactly one distance.
    
    For each length triple, let $N(k_1,k_2,k_3)$ be the set of positive moduli $n$ for which such an Erdős-deep family exists. Is the following classification true?
    
    - For $(k_1,k_2,k_3)\in\{(4,4,3),(6,3,3)\}$, the set $N(k_1,k_2,k_3)$ is infinite.
    - For the following thirteen triples, $N(k_1,k_2,k_3)$ is nonempty and finite:
      $$
      \begin{gathered}
      (6,5,3),\ (6,6,4),\ (6,6,6),\ (7,7,3),\ (9,4,3),\\
      (8,7,4),\ (8,8,5),\ (10,6,4),\ (12,4,4),\\
      (13,5,3),\ (13,7,4),\ (16,5,4),\ (21,6,4).
      \end{gathered}
      $$
    - For every other triple of lengths, $N(k_1,k_2,k_3)$ is empty.

## Source or original work

    Peter J. Dukes and Tao Gaede, Families of Modular Arithmetic Progressions with an Interval of Distance Multiplicities, INTEGERS 23 (2023), Article A25. Preprint DOI 10.48550/arxiv.2208.05527. §5, p. 14, Conjecture 1, all three clauses. Cyclic distance and families are defined in §1, pp. 2–3. Theorem 2 on p. 3 and the common-divisor reduction in §2.3, pp. 6–7, give the length and primitivity conventions.

## Definitions and assumptions

    $n>0$, $k_1\ge k_2\ge k_3\ge3$, $|A_i|=k_i$, and $\gcd(n,g_1,g_2,g_3)=1$. Translating each progression to start at zero preserves its internal distances.
