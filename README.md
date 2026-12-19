# Complete Resolution of the Backelin-Oneto Conjectures on Root-of-Unity Power Ideals

Companion verification repository for:

> **Lluis Eriksson**, *Complete Resolution of the Backelin-Oneto Conjectures on Root-of-Unity Power Ideals: Multicyclic Maximal Rank, Hilbert Functions, and Socle Levelness Dichotomy* (2026).

## Main Results Resolved Unconditionally for All $k \ge 2$, $n \ge 1$, $d \ge 1$

Over any field $\mathbb{K}$ of characteristic $0$ containing a primitive $k$-th root of unity $\xi$ (in particular $\mathbb{C}$), let $D = (k-1)d$, $I_{k,n,d} = ((x_0 + \xi^{g_1} x_1 + \cdots + \xi^{g_n} x_n)^D : (g_1,\ldots,g_n) \in \mathbb{Z}_k^n) \subseteq \mathbb{K}[x_0,\ldots,x_n]$, and $R_{k,n,d} = S/I_{k,n,d}$.

1. **Multicyclic Equivariant Apolarity:** $M_{m,\mathbf{h}} = (I_{k,n,d})_{m,\mathbf{h}}^\perp = \mathbf{y}^{\mathbf{h}} \cdot [(z_1,\ldots,z_n)^{\max(0,m-D+1)}]_q$ whenever $m - \operatorname{wt}(\mathbf{h}) = kq \in k\mathbb{N}$ (where $z_r = y_r^k - y_0^k$).
2. **Backelin-Oneto Conjecture 2 (Maximal Rank of $\mu_{j,\mathbf{h}}$):** For all $0 \le j \le d$ and $D+j-\operatorname{wt}(\mathbf{h}) \in k\mathbb{N}$, $\mu_{j,\mathbf{h}}$ is injective iff $\operatorname{wt}(\mathbf{h}) \le (k-1)(d-j)$ (bijective at equality) and surjective iff $\operatorname{wt}(\mathbf{h}) \ge (k-1)(d-j)$.
3. **Backelin-Oneto Conjecture 3 (Multicyclic Hilbert Function) & Combinatorial Identity:** Exact closed form for $\dim(R_{k,n,d})_{D+j,\mathbf{h}}$ with sharp threshold $\operatorname{wt}(\mathbf{h}) < (k-1)(d-j)$ (documenting the omitted factor $(k-1)$ in Backelin-Oneto's displayed Conjecture 3 and correcting Remark 3.10's off-by-one binomial coefficient), $[R_{k,n,d}]_m = 0$ for all $m \ge kd-1$, top nonzero degree $kd-2$, and two independent proofs of the all-$(k,n,d)$ combinatorial Hilbert-function identity.
4. **Backelin-Oneto Conjecture 1 (Levelness of $R_{2,n,d}$) & Complete Levelness/Gorenstein Dichotomy:** Closed form for $\dim \operatorname{Soc}(R_{k,n,d})_{m,\mathbf{h}}$ for all $(k,n,d,m,\mathbf{h})$; $R_{k,n,d}$ is level iff $k = 2$, $n = 1$, or $d = 1$; $R_{k,n,d}$ is Gorenstein iff $k = 2$ and $\min(n,d) = 1$.

## Verification Layers

```bash
sha256sum -c SHA256SUMS
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
python verify/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BackelinOneto
```

## License

MIT License (see `LICENSE`).
