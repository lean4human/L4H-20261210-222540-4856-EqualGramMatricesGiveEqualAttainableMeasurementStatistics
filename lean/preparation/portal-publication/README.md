# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal Gram matrices give equal attainable measurement statistics

## Original statement

    A labelled pure-state ensemble is a family of unit vectors $\phi_1,\dots,\phi_m\in\mathbb C^{d_1}$, with Gram matrix $G_{ij}=\langle\phi_i|\phi_j\rangle$. A POVM with $r$ outcomes ($r>0$) is a family of PSD matrices $M_1,\dots,M_r$ summing to the identity; its statistics are $\langle\phi_i|M_o|\phi_i\rangle$. Let $\psi_1,\dots,\psi_m\in\mathbb C^{d_2}$ be another family with $\langle\phi_i|\phi_j\rangle=\langle\psi_i|\psi_j\rangle$ for all $i,j$; the dimensions $d_1,d_2$ may differ. Then (a) for every $r>0$ and every $r$-outcome POVM $M$ on $\mathbb C^{d_1}$ there is an $r$-outcome POVM $N$ on $\mathbb C^{d_2}$ with $\langle\phi_i|M_o|\phi_i\rangle=\langle\psi_i|N_o|\psi_i\rangle$ for all $i,o$ (and symmetrically with roles swapped); (b) for every prior vector $\eta$ (nonnegative, summing to 1) the optimal minimum-error successes $\max_M\sum_i\eta_i\langle\phi_i|M_i|\phi_i\rangle$ coincide for the two ensembles.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    $\langle\phi_i\mid\phi_j\rangle=\langle\psi_i\mid\psi_j\rangle$ for all $i,j$; states normalized (pure states). Priors nonnegative and summing to one.
