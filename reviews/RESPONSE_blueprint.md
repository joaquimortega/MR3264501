# Response to the reviews of the blueprint (rvA, rvB)

No blocker. Applied: A-01 to A-06, A-08 to A-13, B-01 to B-07, B-09 to B-11, B-13; B-08 (`p ≠ 0` instead of `1 ≤ p`). A-07: pointers added to M01.
Not applied: the optional weaker hypothesis for Lemma 2.4 in B-01 (the fact is in N-02). B-12: the remark of p. 347 on `φ χ_B` is not formalized, and N-12 says so.
The review files are as the referees wrote them; the last page of Mantero's paper is 480.

## Correction after the freeze (2026-12-24)
`fourierInv_mem_PW` and `exists_aliasing` were frozen for every `p`, and are false for `p = 0` (`MemLp f 0` asks for a support of finite measure). The implementer of `Basic` found the first one, with a compiled
counterexample; the reviews had passed both. They now have the hypothesis `p ≠ 0`. All the other statements with a free exponent were checked for `p = 0`. No statement of `Paper` changes. The tag `scaffold-reviewed` was moved to the corrected statements.
