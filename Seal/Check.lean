/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

import Dockery.Frozen.Theorems.thm2_1_i
import Dockery.Frozen.Theorems.thmC1d
import Dockery.Frozen.Theorems.thmB
import Dockery.Frozen.Theorems.thmA_ii
import Dockery.Final.Providers
import Dockery.ThmC.Theorem
import Dockery.Work.THMB.Final
import Dockery.Work.MIX.ThmAii
import Dockery.Frozen.Linf.Theorems.thmA_i_linf
import Dockery.Frozen.Linf.Theorems.thmA_ii_linf
import Dockery.Frozen.Linf.Theorems.thmB_linf
import Dockery.Frozen.Linf.Theorems.thmC1d_linf
import Dockery.Linf.ThmB.Final
import Dockery.Linf.ThmC.Final
import Dockery.Linf.ThmAii.Final

/-!
# Seal check: proved theorems against the frozen statements

Each proved theorem has, up to definitional unfolding checked by `rfl`, exactly the type of its
frozen statement. The frozen statements are sealed (their bodies are `by exact` the proved
theorem), so this check is also implied by the frozen files themselves. The module is kept out of
the default build targets.

## References

* A. Yan and K.-Y. Lam, joint paper on the Dockery conjecture (manuscript, version of
  21 December 2026), Theorems A, B and C; for bounded measurable `m`, the revision of
  29 December 2026.
-/

public section

example : type_of% @Dockery.thm2_1_i = type_of% @Dockery.Proof.thm2_1_i_final := rfl

example : type_of% @Dockery.thmC1d = type_of% @Dockery.Proof.thmC1d_final := rfl

example : type_of% @Dockery.thmB = type_of% @Dockery.Proof.thmB_final := rfl

example : type_of% @Dockery.thmA_ii = type_of% @Dockery.Proof.thmA_ii_final := rfl

example : type_of% @Dockery.Linf.thmA_i_linf =
    type_of% @Dockery.Proof.Linf.thmA_i_linf_final := rfl

example : type_of% @Dockery.Linf.thmA_ii_linf =
    type_of% @Dockery.Proof.Linf.thmA_ii_linf_final := rfl

example : type_of% @Dockery.Linf.thmB_linf = type_of% @Dockery.Proof.Linf.thmB_linf_final := rfl

example : type_of% @Dockery.Linf.thmC1d_linf =
    type_of% @Dockery.Proof.Linf.thmC1d_linf_final := rfl

end
