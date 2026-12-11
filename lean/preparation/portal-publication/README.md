# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonnegativity of signed sums of reduced-state trace powers

## Original statement

    Let $n$ be any positive integer and $S=\{1,\ldots,n\}$. Let $|\psi\rangle$ be any normalized pure state in $(\mathbb C^2)^{\otimes n}$. For each $A\subseteq S$, let $\rho_A$ be the reduced density matrix of $|\psi\rangle$ on $A$. Is the following inequality true for every integer $K\geq 3$ and every bit string $z=(z_i)_{i\in S}\in\{0,1\}^{S}$?
    
    $$
    q_K(z)=2^{-n}\sum_{A\subseteq S}(-1)^{\sum_{i\in A}z_i}\operatorname{Tr}(\rho_A^K)\ \geq\ 0.
    $$

## Source or original work

    Xiaoyu Liu, Johannes Knörzer, Zherui Jerry Wang, and Jordi Tura, Generalized Concentratable Entanglement via Parallelized Permutation Tests, arXiv preprint version one, 2024. Journal publication in Physical Review Research 7, L032022, 2025. The question is posed in the preprint. Pages nineteen through twenty-one, appendix B, subsection two a, from equation B eight through the discussion following figure six.

## Definitions and assumptions

    The state satisfies $\langle\psi|\psi\rangle=1$, and $\rho_A=\operatorname{Tr}_{S\setminus A}(|\psi\rangle\langle\psi|)$. The summation includes the empty subset, with $\operatorname{Tr}(\rho_\varnothing^K)=1$. The power $\rho_A^K$ is the ordinary integer matrix power.
