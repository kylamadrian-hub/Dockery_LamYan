/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

import Dockery.Final.Providers
import Dockery.ThmC.Theorem
import Dockery.Frozen.Theorems.thm2_1_i
import Dockery.Frozen.Theorems.thmC1d
import Dockery.Work.THMB.Final
import Dockery.Work.MIX.ThmAii
import Dockery.Frozen.Theorems.thmB
import Dockery.Frozen.Theorems.thmA_ii
import Dockery.Linf.ThmB.Final
import Dockery.Linf.ThmC.Final
import Dockery.Linf.ThmAii.Final
import Dockery.Frozen.Linf.Theorems.thmA_i_linf
import Dockery.Frozen.Linf.Theorems.thmA_ii_linf
import Dockery.Frozen.Linf.Theorems.thmB_linf
import Dockery.Frozen.Linf.Theorems.thmC1d_linf

/-!
# Axiom audit

Prints the axioms of the eight sealed frozen theorems (Theorems A(i), A(ii), B and C, for
Hölder and for bounded measurable `m`) and of the proved theorems they are sealed with.
Expected output for each: `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Dockery.Proof.thm2_1_i_final
#print axioms Dockery.Proof.thmC1d_final
#print axioms Dockery.thm2_1_i
#print axioms Dockery.thmC1d
#print axioms Dockery.Proof.thmB_final
#print axioms Dockery.Proof.thmA_ii_final
#print axioms Dockery.thmB
#print axioms Dockery.thmA_ii
#print axioms Dockery.Proof.Linf.thmA_i_linf_final
#print axioms Dockery.Linf.thmA_i_linf
#print axioms Dockery.Proof.Linf.thmA_ii_linf_final
#print axioms Dockery.Linf.thmA_ii_linf
#print axioms Dockery.Proof.Linf.thmB_linf_final
#print axioms Dockery.Linf.thmB_linf
#print axioms Dockery.Proof.Linf.thmC1d_linf_final
#print axioms Dockery.Linf.thmC1d_linf
