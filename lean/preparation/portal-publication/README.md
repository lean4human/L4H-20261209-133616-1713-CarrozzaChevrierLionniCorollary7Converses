# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Carrozza–Chevrier–Lionni converses to Corollary 7 on irreducible multipartite entanglement

## Original statement

    Does at least one of the following two universal converses to Corollary 7 hold?
    
    1. For every integer $D\ge 3$, all positive finite local dimensions, every normalized irreducibly $D$-partite entangled complex pure state $\psi$ and every integer $n\ge 2$, one has $R_{\sigma}^{(n)}(\psi)>0$ for every $\sigma\in S_D$.
    
    2. For every integer $D\ge 3$, all positive finite local dimensions, every normalized irreducibly $D$-partite entangled complex pure state $\psi$ and every integer $n\ge 2$, one has $R^{(n)}(\psi)>0$.

## Source or original work

    Sylvain Carrozza, Johann Chevrier and Luca Lionni, Detection of genuine multipartite entanglement by means of entanglement monotones, arXiv:2611.27660v1 (2026). p. 5, paragraph immediately after Corollary 7, beginning “In general, whether the converse implication also holds”.

## Definitions and assumptions

    The state $\psi\in\bigotimes_{i=1}^D\mathbb C^{d_i}$ has norm one and each $d_i$ is a positive integer. Definition 1 and Eq. (9) define irreducibility as the absence of a product decomposition into normalized pure states supported on proper subsets of the parties, up to local-unitary equivalence with local isometries when dimensions differ. Supports may overlap. Factors can be described by a finite list with one-dimensional legs off their supports. Grouping factors with the same support and inserting unit factors recovers the product indexed by proper subsets in Eq. (9).
    
    For a permutation $\sigma$, let $A_\sigma(\psi)$ be the open colored-graph contraction of Eq. (24) and let $X_\sigma=A_\sigma(\psi)A_\sigma(\psi)^\dagger$. Eqs. (25)–(30) give $R_\sigma^{(n)}(\psi)=-\log\!\left(\operatorname{tr}(X_\sigma^n)/(\operatorname{tr}X_\sigma)^n\right)$. Lemma 5 gives positivity of the traces for unit states. Eq. (31) gives $R^{(n)}(\psi)=(D!)^{-1}\sum_{\sigma\in S_D} R_\sigma^{(n)}(\psi)$.
