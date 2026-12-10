# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does adding the maximally mixed state to a minimal state design maximize multicopy discriminability?

## Original statement

    Let $d,k\ge 1$ be integers, and let $N'(d,k)$ be the smallest size of a weighted quantum state $k$-design on $\mathbb C^d$. Does the following hold for every $d$ and $k$?
    
    For every weighted state $k$-design $(\rho_i,p_i)_{i=1}^{N'(d,k)}$ of this smallest size, append the maximally mixed state $I_d/d$ to the family $(\rho_i)_{i=1}^{N'(d,k)}$. Is the resulting family at least as $k$-copy discriminable as every family of $N'(d,k)+1$ density matrices on $\mathbb C^d$, allowing arbitrary mixed states in the competing family?
    
    Here the $k$-copy discriminability of a family $\tau=(\tau_i)_{i=1}^{N}$ is
    $$
    \operatorname{Discr}_k(\tau)=
    \max_{\substack{M_i\succeq 0\\ \sum_{i=1}^{N} M_i=I_{d^k}}}
    \frac{1}{N}\sum_{i=1}^{N}\operatorname{Tr}(\tau_i^{\otimes k}M_i),
    $$
    where the $M_i$ act jointly on $(\mathbb C^d)^{\otimes k}$.

## Source or original work

    Maria Kvashchuk, Polina Chernyshova, Lucas E. A. Porto, Ties-A. Ohst, Lucas B. Vieira, and Marco Túlio Quintino, The most discriminable quantum states in the multicopy regime, arXiv:2604.26927v3 (5 October 2026). §12, Question 4, pp. 21–22. The proposed construction is in §11.2, p. 21.

## Definitions and assumptions

    A density matrix is positive semidefinite with trace one. For a weighted state $k$-design, $p_i\ge 0$, $\sum_i p_i=1$, and each $\rho_i$ with $p_i>0$ is pure. The moment condition is
    $$
    \sum_i p_i\rho_i^{\otimes k}=
    \frac{\Pi_{\mathrm{sym}}(d,k)}{\operatorname{Tr}(\Pi_{\mathrm{sym}}(d,k))},
    $$
    where $\Pi_{\mathrm{sym}}(d,k)$ projects onto the symmetric subspace of $(\mathbb C^d)^{\otimes k}$. Every label in either discrimination task has prior probability $1/(N'(d,k)+1)$, independently of the design weights.
