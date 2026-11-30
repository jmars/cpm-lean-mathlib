/-
  Companion/Audit.lean — the axiom audit of U3's first entries.

  The gate (scripts/companion-check.sh rule 5) compiles this file with
  `lake env lean`, bans `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`,
  requires every printed axiom to lie in {propext, Quot.sound, Classical.choice},
  and checks COMPLETENESS BOTH WAYS: every theorem of Companion/*.lean must be
  audited here, and every line here must name a theorem that exists.

  `Quot.sound`/`Classical.choice` are unavoidable: the public lane's `Rat`
  lemmas are `simp` proofs and mathlib's matrix order is built on `CFC` and
  `Classical`. Zero-choice is the public lane's recorded wall (ledger #1238),
  not something this lane could buy back.
-/
import Companion.Complex
import Companion.ChoiComplex
import Companion.CPMCat
import Companion.PresheafCat
import Companion.DenoteObj
import Companion.Denote
import Companion.DenoteCtx
import Companion.DenoteLamFix
import Companion.DenoteLaws
import Companion.DenoteCone
import Companion.DenoteTerms
import Companion.Ind

/-! ## Companion/Complex.lean — the scalar bridge and its entrywise lift -/

#print axioms Companion.toComplex_add
#print axioms Companion.toComplex_mul
#print axioms Companion.toComplex_conj
#print axioms Companion.toComplex_zero
#print axioms Companion.toComplex_one
#print axioms Companion.toComplex_ofRat
#print axioms Companion.toComplex_injective
#print axioms Companion.matToC_dagger
#print axioms Companion.matToC_matId
#print axioms Companion.matToC_injective
#print axioms Companion.toComplex_sumL_toFinset
#print axioms Companion.sumL_eq_finset_sum
#print axioms Companion.matToC_mcomp

/-! ## Companion/ChoiComplex.lean — alignment, the two directions, the witness -/

#print axioms Companion.matToC_choi
#print axioms Companion.matToC_ptrace1
#print axioms Companion.matToC_tpSum
#print axioms Companion.isTP_iff_mat
#print axioms Companion.ptrace1_choiMat
#print axioms Companion.kraus_choi_psd_ℂ
#print axioms Companion.choiMatrix_reshape
#print axioms Companion.psd_choi_kraus_ℂ
#print axioms Companion.choi_psd_iff_kraus_ℂ
#print axioms Companion.J3_psd_ℂ

/-! ## Companion/CPMCat.lean — the category, the functor, the same-chain theorems -/

#print axioms Companion.channel_comp_apply
#print axioms Companion.channel_isChannel
#print axioms Companion.growFun_obj
#print axioms Companion.growFun_map_apply
#print axioms Companion.growFun_map_tp

/-! ## Companion/Ind.lean — the ind-object and its universal property -/

#print axioms Companion.growInd_universal
#print axioms Companion.growInd_isIndObject
#print axioms Companion.growInd_canonical
#print axioms Companion.growFun_dims_unbounded

/-! ## Companion/PresheafCat.lean — S0, the presheaf bridge -/

#print axioms Companion.levelEquiv_symm_apply
#print axioms Companion.levelEquiv_basis
#print axioms Companion.basis_map_levelEquiv
#print axioms Companion.matConj_matConj_symm
#print axioms Companion.matConj_symm_matConj
#print axioms Companion.mcomp_matConj
#print axioms Companion.dagger_matConj
#print axioms Companion.msuml_matConj
#print axioms Companion.kSandwich_matConj
#print axioms Companion.chanApply_matConj
#print axioms Companion.tpSum_matConj
#print axioms Companion.matConj_matId
#print axioms Companion.isTP_matConj
#print axioms Companion.toFunctor_shiftP_obj
#print axioms Companion.toFunctor_shiftP

#print axioms Companion.constFun_obj
#print axioms Companion.constFun_map_apply
#print axioms Companion.laterFun_obj
#print axioms Companion.streamFun_obj
#print axioms Companion.knower_clause_classical
#print axioms Companion.tensorObj_dim
#print axioms Companion.tensorPow_dim
#print axioms Companion.tensor_ops_tp
#print axioms Companion.traceDim_zero
#print axioms Companion.trace_level_coproduct
#print axioms Companion.traceSummand_eq_tensorPow
#print axioms Companion.copair_ops_tp
#print axioms Companion.dimAt_unit
#print axioms Companion.dimAt_content
#print axioms Companion.dimAt_knower
#print axioms Companion.dimAt_later
#print axioms Companion.dimAt_tensor
#print axioms Companion.dimAt_arrow
#print axioms Companion.dimAt_stream
#print axioms Companion.dimAt_trace
#print axioms Companion.dimAt_unit_eq
#print axioms Companion.dimAt_content_eq
#print axioms Companion.dimAt_content_shift

/-! ## Companion/DenoteObj.lean — S1b: the enumeration lemma and the Kronecker arrow -/

#print axioms Companion.map_val_finRange
#print axioms Companion.length_kronElems
#print axioms Companion.kronElems_append_left
#print axioms Companion.kronElems_map_left
#print axioms Companion.finProdFinEquiv_val
#print axioms Companion.enum_val
#print axioms Companion.kronElems_finRange_map_finProdFinEquiv
#print axioms Companion.chanAction
#print axioms Companion.chanTP
#print axioms Companion.kronArrow_val
#print axioms Companion.kronArrow_isChannel
#print axioms Companion.kronArrow_id_apply

/-! ## Companion/DenoteObj.lean — S1b: the matrix arithmetic a `map_comp` will need -/

#print axioms Companion.mcomp_kron
#print axioms Companion.sumL_pair_map
#print axioms Companion.sumL_kron4
#print axioms Companion.sumL_swap4

/-! ## S1c — the Choi form, the tensor's two action laws, and the bifunctor -/

#print axioms Companion.mul_mul_swap
#print axioms Companion.mul_mul_mul_mul
#print axioms Companion.kSandwich_apply
#print axioms Companion.chanApply_apply
#print axioms Companion.mul_matUnit
#print axioms Companion.sum_pair_ite
#print axioms Companion.chanApply_matUnit
#print axioms Companion.choi_eq_action
#print axioms Companion.action_apply
#print axioms Companion.choi_kron
#print axioms Companion.prodAct_apply
#print axioms Companion.ite_pair_eq
#print axioms Companion.sum_pair_ite_rev
#print axioms Companion.prodAct_id
#print axioms Companion.kronArrow_prodAct
#print axioms Companion.kronArrow_map_id
#print axioms Companion.choi_comp
#print axioms Companion.prodAct_apply_pairs
#print axioms Companion.mul_quad_assoc
#print axioms Companion.sum_choi_factor
#print axioms Companion.prodAct_comp
#print axioms Companion.kronArrow_map_comp
#print axioms Companion.tensorFunctor_obj

/-! ## Companion/DenoteObj.lean §12-§14 — the trace clause, the TOTAL object table,
and the context table (S2's object side) -/

#print axioms Companion.traceFun_obj
#print axioms Companion.traceFun_map_apply
#print axioms Companion.traceBound_eq
#print axioms Companion.objOf_obj_succ
#print axioms Companion.objOf_obj
#print axioms Companion.dimOf_unit
#print axioms Companion.dimOf_content
#print axioms Companion.dimOf_knower
#print axioms Companion.dimOf_knowledge
#print axioms Companion.dimOf_value
#print axioms Companion.dimOf_stream
#print axioms Companion.dimOf_trace
#print axioms Companion.dimOf_later
#print axioms Companion.dimOf_tensor
#print axioms Companion.dimOf_arrow
#print axioms Companion.objOfCtx_nil
#print axioms Companion.objOfCtx_singleton
#print axioms Companion.objOfCtx_cons_cons

/-! ## Companion/Denote.lean — the term table's two proposition-shaped rows -/

#print axioms Companion.denote_obj_effect
#print axioms Companion.denote_app_fence

/-! ## Companion/DenoteCtx.lean — WALL A's cell-level coherences -/

#print axioms Companion.permMat_apply
#print axioms Companion.permMat_sandwich
#print axioms Companion.permMat_tp
#print axioms Companion.permChan_val
#print axioms Companion.permChan_trans
#print axioms Companion.permChan_refl
#print axioms Companion.braidEquiv_trans
#print axioms Companion.trans_symm_trans
#print axioms Companion.prodComm_prodComm
#print axioms Companion.braid_cast_differ_at_2_3
#print axioms Companion.braidEquiv_val_2_3
#print axioms Companion.braidChan_braid
#print axioms Companion.ctxDim_nil
#print axioms Companion.ctxDim_singleton
#print axioms Companion.ctxDim_cons_cons
#print axioms Companion.objOfCtx_obj
#print axioms Companion.ctxAppend_nil
#print axioms Companion.ctxAppend_singleton_nil
#print axioms Companion.ctxAppend_singleton_cons
#print axioms Companion.ctxAppend_cons_cons

/-! ## Companion/DenoteCtx.lean §5-§13 — the naturality lift (S2c)
   Lemma (a), lemma (b), the Choi bookkeeping, the four naturality
   identities, the natural transformations and Wall A's lift. -/

#print axioms Companion.matConj_prodCongr_kron
#print axioms Companion.matConj_matUnit
#print axioms Companion.assoc_symm_eq
#print axioms Companion.unitorL_symm_eq
#print axioms Companion.unitorR_symm_eq
#print axioms Companion.kronElems_nodup
#print axioms Companion.kronElems_complete
#print axioms Companion.choi_prodAct
#print axioms Companion.choi_kronArrow
#print axioms Companion.choi_permChan
#print axioms Companion.finCongr_trans_symm
#print axioms Companion.assoc_cast_eq
#print axioms Companion.assoc_split_fst
#print axioms Companion.assoc_split_snd_fst
#print axioms Companion.assoc_split_snd_snd
#print axioms Companion.permChan_val_apply
#print axioms Companion.assoc_nat
#print axioms Companion.choi_id
#print axioms Companion.matUnit_fin_one
#print axioms Companion.braid_symm_split
#print axioms Companion.braid_symm_split_inv
#print axioms Companion.unitorL_nat
#print axioms Companion.unitorR_nat
#print axioms Companion.braid_nat
#print axioms Companion.tensorFunctorMap_id
#print axioms Companion.ctxAppendNT_nil
#print axioms Companion.ctxAppendNT_singleton_nil
#print axioms Companion.ctxAppendNT_cons_cons
#print axioms Companion.unitorRInv_nat

/-! ## Companion/DenoteLamFix.lean — S2d: the lam and fix rows (WALL B) -/

#print axioms Companion.carrier_state_has_kraus_ℂ
#print axioms Companion.chanChoiMat_psd
#print axioms Companion.chanChoiMat_ptrace
#print axioms Companion.choi_determines
#print axioms Companion.conj_invDim
#print axioms Companion.conj_ofRat
#print axioms Companion.constFun_component_rigid
#print axioms Companion.denote_fix_law
#print axioms Companion.dim_cancel
#print axioms Companion.fixPoint_isFixed_of_idem
#print axioms Companion.fixPoint_succ
#print axioms Companion.fixPoint_unique
#print axioms Companion.fixPoint_val
#print axioms Companion.fixPoint_zero
#print axioms Companion.isTP_fin_index
#print axioms Companion.lamOps_conj_mul
#print axioms Companion.lamOps_conj_mul'
#print axioms Companion.lamOps_tp
#print axioms Companion.lamPoint_isChannel
#print axioms Companion.lamSpread_state
#print axioms Companion.map_get_finRange
#print axioms Companion.matToC_chanChoi
#print axioms Companion.mul4_swap
#print axioms Companion.ofRat_add
#print axioms Companion.ofRat_mul
#print axioms Companion.root_choi_fin_index
#print axioms Companion.scale_dim
#print axioms Companion.scale_dim_mul
#print axioms Companion.scale_scale
#print axioms Companion.sumL_map_const
#print axioms Companion.sumL_map_const_of
#print axioms Companion.sumL_matId_diag
#print axioms Companion.tower_stream_isFixed
#print axioms Companion.tower_stream_stabilizes
#print axioms Companion.tower_stream_unique
#print axioms Companion.tpSum_fin_index

/-! ## Companion/DenoteLaws.lean — the four laws of S3 -/

#print axioms Companion.bindSplit_inv
#print axioms Companion.bindSplitInv_inv
#print axioms Companion.chainTerm_app_headed
#print axioms Companion.chain_depth
#print axioms Companion.chain_emissions
#print axioms Companion.denote_fix_guarded_law
#print axioms Companion.denote_fix_shift
#print axioms Companion.denote_next_comp
#print axioms Companion.denote_next_law
#print axioms Companion.lane_one_channel_per_tick
#print axioms Companion.objOf_tickTy
#print axioms Companion.permChan_symm_comp
#print axioms Companion.permChan_symm_comp'
#print axioms Companion.serialization_corollary
#print axioms Companion.shiftAsFunctor_constFun
#print axioms Companion.shiftNat_comp
#print axioms Companion.shiftNat_constPoint
#print axioms Companion.shiftNat_id
#print axioms Companion.substHead_eq_substSplit
#print axioms Companion.substSplit_comp
#print axioms Companion.substSplit_identity
#print axioms Companion.substSplit_identity_single
#print axioms Companion.tickFunctor_unitFun
#print axioms Companion.tickPow_unitFun
#print axioms Companion.tickRow_depth
#print axioms Companion.tickRow_succ
#print axioms Companion.unitorRInvNT_comp
#print axioms Companion.unitorRInv_comp
#print axioms Companion.unitorRNT_comp
#print axioms Companion.unitorR_comp

/-! ## Companion/DenoteCtx.lean §2 + §15 — S5: the inverse associator and the
two structural rows (`contr`, `weak`). `assocInv`'s naturality is the mirror of
§8's `assoc_nat`; the constancy unit is what dcare's non-linearity gate buys. -/

#print axioms Companion.assocChan_assocInv
#print axioms Companion.assocInv_assocChan
#print axioms Companion.assocInv_tp
#print axioms Companion.assocInv_nat
#print axioms Companion.tensorFunctor_constFun
#print axioms Companion.objOf_eq_constFun_of_not_linear
#print axioms Companion.ctxAppendNT_singleton_cons
#print axioms Companion.ctxAppendNT_singleton
#print axioms Companion.substId_eq_id
#print axioms Companion.substCtx_nil
#print axioms Companion.substCtx_cons
#print axioms Companion.substCtx_self
#print axioms Companion.substGen_identity
#print axioms Companion.substGen_nil
#print axioms Companion.substHead_identity
#print axioms Companion.substGen_comp
#print axioms Companion.substGen_cons
#print axioms Companion.braidNT_braid
#print axioms Companion.tensorFunctorMap_comp
#print axioms Companion.tensorFunctorMap_braid_cancel
#print axioms Companion.assocInvNT_comp
#print axioms Companion.assocNT_comp
#print axioms Companion.leteCoherence_inv
#print axioms Companion.leteInvAssocRoute_inv
#print axioms Companion.unitorRInvNT_braidNT
#print axioms Companion.leteCoherence_eq_invAssocRoute_nil

/-! ## Companion/DenoteCone.lean (S7) — the tick cone and the delay's direction -/

#print axioms Companion.tickOf_app
#print axioms Companion.tickOf_constFun
#print axioms Companion.towerP_res_tick
#print axioms Companion.levChan_towerP_tick
#print axioms Companion.tickOf_natural
#print axioms Companion.delay_law_shift
#print axioms Companion.fixOf_isSolution
#print axioms Companion.fixOf_unique
#print axioms Companion.delaySolution_of_point
#print axioms Companion.delaySolution_unique_iff
#print axioms Companion.delaySolution_unique_of_subsingleton
#print axioms Companion.prepOp_tp
#print axioms Companion.prepPoint_ne
#print axioms Companion.constPoint_injective
#print axioms Companion.delay_not_unique
#print axioms Companion.no_fix_of_constTwo
#print axioms Companion.fixRow_iff_delaySolution
#print axioms Companion.cone_recovers_guarded_law
#print axioms Companion.dimOf_pos
#print axioms Companion.denote?_var_content
#print axioms Companion.denote?_unit
#print axioms Companion.denote?_nil
#print axioms Companion.denote?_gen
#print axioms Companion.denote?_terminate
#print axioms Companion.denote?_red
#print axioms Companion.denote?_obj
#print axioms Companion.denote_var_eq_id
#print axioms Companion.tensorFunctorMap_var
#print axioms Companion.denote_pair_vars
#print axioms Companion.denote?_pairVV
#print axioms Companion.denote?_pairVV_apply
#print axioms Companion.denote?_consVV
#print axioms Companion.denote?_snocVV
#print axioms Companion.denote?_weakVar
#print axioms Companion.denote?_contrVV
#print axioms Companion.denote?_tickTyped
#print axioms Companion.denote?_lamId
#print axioms Companion.denote?_leteVV
#print axioms Companion.denote?_appGen
#print axioms Companion.denote?_nextVar
#print axioms Companion.denote?_fix
