# Minimax Constant Collapse, Centered Diagonal Sandwiches, and Sharp Binary Lind–Singmaster Counting for Repeated Entries in Pascal's Triangle

**Author:** Lluis Eriksson  
**Target Preprint:** Amir Leshem & Eitan Sayag, *On the density of repeated entries in Pascal's triangle* (`arXiv:2611.34736v1`, 25 Nov 2026)  
**Licenses:** Manuscript & figures under `CC-BY-4.0`; Lean 4 formalization, Python verifier, tests, and SHA-256 certificates under `MIT`.

## Main Breakthroughs

1. **Theorem 1 (Global Constant Collapse & Minimax Optimality for $A_H(x)$, $H \ge 2$):**
   - Tightens Leshem & Sayag's Proposition 3.7 uniformly for **all** $x \ge 3$ from $C = 2$ to $C = \frac{113}{100} = 1.13$ (and asymptotically to $(\ln 5)^{1/4} \approx 1.1263375$, a **$43.68\%$ exponent reduction**), using only their own inputs ($J(2,3)=3$, $J(2,4)=1$, Rémond's $5^{s^4-64}$ bound, and exact enumeration of $E_2 \cap [1, 10^6]$).
   - Proves the **exact minimax theorem** $\lim_{x\to\infty} \frac{(\log\log x)^{1/4}}{\log x} \min_{D\ge 4} \log(C_D^{\mathrm{Rem}} + P_{D+1}(x)) = (\ln 5)^{1/4}$, showing $(\ln 5)^{1/4}$ is the unimprovable limit of the Rémond-vs-diagonal decomposition.
   - Sharpens the effective Bombieri–Pila exponent (Proposition 3.3) by a factor of $2$ for $A_2(x)$ ($1/6 \to 1/12$) and from $1/12 \to 1/15$ for $A_3(x)$ via the four completely solved pairs $\{(2,3),(2,4),(3,4),(2,5)\}$.
2. **Theorem 2 (Stirling-Centered Two-Sided Diagonal Sandwich & Bias-Free $A_1(x)$ Expansion):**
   - Proves the exact universal two-sided centered sandwich $\big(m - \frac{3(k^2-1)}{64m}\big)^k \le (n)_k < m^k$ ($m = n - \frac{k-1}{2}$) for all $k \ge 2, n \ge 2k$, yielding the zero-unknown-constant counting bracket $\lfloor X_k - \frac{3k-1}{2} \rfloor \le \#(T_k \cap [1, x]) \le \lfloor X_k - \frac{3k-1}{2} + \frac{3(k^2-1)}{64 X_k} \rfloor$ and removing the $-\frac{3}{4}(K-1)(K+2)$ systematic bias from Leshem & Sayag's Theorem 1.2(1).
3. **Theorem 3 (Exact Golden-Ratio Collapse & Sharp $\{0,1\}$ Lind–Singmaster Counting Law):**
   - Proves the three exact Lucas identities $5 n_i = L_{4i+5} - 1$, $5 k_i = L_{4i+3} - 4$, $5(n_i - k_i) = L_{4i+4} + 3$ and collapses Leshem & Sayag's entropy constant $\frac{\varphi^5}{5} h(\varphi^{-2})$ to $\frac{\varphi^4}{\sqrt{5}} \ln\varphi$.
   - Derives the exact three-term Robbins–Stirling expansion $\log b_i = c\varphi^{4i} - 2i\ln\varphi - \frac{1}{2}\ln\frac{2\pi\varphi^4}{5} + O(\varphi^{-4i})$ and collapses Proposition A.1's unspecified $O(1)$ error to the exact sharp binary law $\#(\mathcal{F}\cap[1,x]) - \lfloor\frac{\log\log x - \log c}{4\log\varphi}\rfloor \in \{0, 1\}$ for every $x \ge 3003$, with $100\%$ asymptotic density of exact floor equality.

## Reproducibility

```bash
cd lean && lake build
python verification/verify_paper101.py
pytest -q tests/test_verify_paper101.py
python scripts/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
