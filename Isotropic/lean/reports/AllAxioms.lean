import Paper1

-- Paper1/AffineQC.lean
#print axioms Paper1.affine_of_rays

-- Paper1/BeyondRoot.lean
#print axioms Paper1.beyond_root

-- Paper1/Blocks.lean
#print axioms Paper1.diskRadius
#print axioms Paper1.diskExcess
#print axioms Paper1.diskRadius_continuous
#print axioms Paper1.diskRadius_qc
#print axioms Paper1.determinant_qc
#print axioms Paper1.determinant_mean
#print axioms Paper1.diskExcess_qc
#print axioms Paper1.diskRadius_error
#print axioms Paper1.two_s_qc

-- Paper1/Cell.lean
#print axioms Paper1.jac_continuous
#print axioms Paper1.cell_integrable
#print axioms Paper1.qc_limit

-- Paper1/Column.lean
#print axioms Paper1.column
#print axioms Paper1.rotate_column
#print axioms Paper1.qc_column

-- Paper1/Comparison.lean
#print axioms Paper1.comparison_under_contacts

-- Paper1/ComparisonSetup.lean
#print axioms Paper1.comparisonH
#print axioms Paper1.comparison_roots
#print axioms Paper1.radialTilt_mul
#print axioms Paper1.radialTilt_lt
#print axioms Paper1.Tilted.stationary_sign

-- Paper1/ConeContact.lean
#print axioms Paper1.affine_contact
#print axioms Paper1.moved_contact

-- Paper1/Contact.lean
#print axioms Paper1.Tilted
#print axioms Paper1.exists_tilted
#print axioms Paper1.Tilted.lower
#print axioms Paper1.Tilted.of_support
#print axioms Paper1.Tilted.upper
#print axioms Paper1.Tilted.derivative
#print axioms Paper1.Tilted.gap_le
#print axioms Paper1.Tilted.gap_eq
#print axioms Paper1.Tilted.gap_derivative

-- Paper1/ContactDefs.lean
#print axioms Paper1.PcContact
#print axioms Paper1.QcContact
#print axioms Paper1.reflection
#print axioms Paper1.mirror
#print axioms Paper1.reflection_sq
#print axioms Paper1.reflection_det
#print axioms Paper1.mirror_twice
#print axioms Paper1.s_reflect
#print axioms Paper1.t_reflect

-- Paper1/ContactTransfer.lean
#print axioms Paper1.profile_mirror
#print axioms Paper1.PcContact.reflect
#print axioms Paper1.QcContact.reflect
#print axioms Paper1.normalize_moduli
#print axioms Paper1.PcContact.rescale
#print axioms Paper1.QcContact.rescale

-- Paper1/Converse.lean
#print axioms Paper1.qc_midpoint
#print axioms Paper1.qc_implies_roc
#print axioms Paper1.converse

-- Paper1/Core.lean
#print axioms Paper1.volume_cell
#print axioms Paper1.qc_const
#print axioms Paper1.symmetric_lift
#print axioms Paper1.det_moduli
#print axioms Paper1.det_midpoint
#print axioms Paper1.convex_poly
#print axioms Paper1.super_nonneg
#print axioms Paper1.sub_poly_iff
#print axioms Paper1.perspective
#print axioms Paper1.poly_of_perspective
#print axioms Paper1.super_nec
#print axioms Paper1.sub_nec
#print axioms Paper1.sub_suff

-- Paper1/DenseQC.lean
#print axioms Paper1.qc_dense

-- Paper1/DenseSupport.lean
#print axioms Paper1.poly_dense

-- Paper1/DiskShape.lean
#print axioms Paper1.s_continuous
#print axioms Paper1.t_continuous
#print axioms Paper1.disk_continuous
#print axioms Paper1.disk_inside
#print axioms Paper1.disk_outside

-- Paper1/DualSlope.lean
#print axioms Paper1.tilt_derivative
#print axioms Paper1.tilt_crossing

-- Paper1/Endpoint.lean
#print axioms Paper1.support_exists
#print axioms Paper1.endpoint_support

-- Paper1/Envelope.lean
#print axioms Paper1.poly_of_supports

-- Paper1/FixedPlane.lean
#print axioms Paper1.fixed_plane_bound

-- Paper1/Forward.lean
#print axioms Paper1.ray_cqc
#print axioms Paper1.TwoForms.qc
#print axioms Paper1.Regular.qc
#print axioms Paper1.forward

-- Paper1/FrobPower.lean
#print axioms Paper1.frob_strict
#print axioms Paper1.frob_iso
#print axioms Paper1.frob_profile

-- Paper1/GlueAlgebra.lean
#print axioms Paper1.glue_algebra

-- Paper1/GlueDefs.lean
#print axioms Paper1.glue
#print axioms Paper1.onCone

-- Paper1/GlueKernel.lean
#print axioms Paper1.kernel
#print axioms Paper1.kernel_cqc
#print axioms Paper1.comparison_slope

-- Paper1/GlueQC.lean
#print axioms Paper1.glue_qc

-- Paper1/Interior.lean
#print axioms Paper1.interiorMatrices
#print axioms Paper1.moduli_bound
#print axioms Paper1.interior_dense

-- Paper1/KernelIntegral.lean
#print axioms Paper1.kernel_integral

-- Paper1/LeftComparison.lean
#print axioms Paper1.before_first_root

-- Paper1/LiftPlane.lean
#print axioms Paper1.lift_plane_contact

-- Paper1/Line.lean
#print axioms Paper1.wave_limit
#print axioms Paper1.line_convex_of_midpoint

-- Paper1/LocalComparison.lean
#print axioms Paper1.StrictRankOne
#print axioms Paper1.planeGap
#print axioms Paper1.concordant_gain
#print axioms Paper1.local_gain

-- Paper1/LocalGrowth.lean
#print axioms Paper1.strict_min_of_second
#print axioms Paper1.sign_of_negative_derivative

-- Paper1/Main.lean
#print axioms Paper1.main_goal

-- Paper1/MiddleComparison.lean
#print axioms Paper1.Tilted.middle_bound

-- Paper1/Moduli.lean
#print axioms Paper1.s_convex
#print axioms Paper1.t_convex
#print axioms Paper1.u_sq_convex
#print axioms Paper1.det_le_u_sq

-- Paper1/Opposite.lean
#print axioms Paper1.opposite_gain

-- Paper1/Perturb.lean
#print axioms Paper1.perturb
#print axioms Paper1.Regular
#print axioms Paper1.Regular.roc
#print axioms Paper1.Regular.strict_profile
#print axioms Paper1.perturb_regular
#print axioms Paper1.perturb_converges

-- Paper1/PolyLimit.lean
#print axioms Paper1.poly_limit

-- Paper1/PowerQC.lean
#print axioms Paper1.power_qc

-- Paper1/PowerShape.lean
#print axioms Paper1.comparison_shape

-- Paper1/Profile.lean
#print axioms Paper1.profile
#print axioms Paper1.profile_convex
#print axioms Paper1.homogeneous_zero
#print axioms Paper1.signed_isotropy
#print axioms Paper1.profile_rep

-- Paper1/QCOperations.lean
#print axioms Paper1.CQC
#print axioms Paper1.CQC.add
#print axioms Paper1.CQC.mul
#print axioms Paper1.CQC.reflect
#print axioms Paper1.det_cqc
#print axioms Paper1.plane_formula
#print axioms Paper1.plane_cqc
#print axioms Paper1.excess_cqc
#print axioms Paper1.integral_cqc

-- Paper1/QcIntegral.lean
#print axioms Paper1.qc_integral
#print axioms Paper1.qc_on_bounded

-- Paper1/Quadratic.lean
#print axioms Paper1.quadratic

-- Paper1/Radial.lean
#print axioms Paper1.radialTilt
#print axioms Paper1.radialGap
#print axioms Paper1.radial_identity
#print axioms Paper1.radial_derivative

-- Paper1/RadialMinimum.lean
#print axioms Paper1.radialTilt_continuousAt
#print axioms Paper1.Tilted.gap_scaled
#print axioms Paper1.Tilted.critical_local
#print axioms Paper1.Tilted.compare_between_roots

-- Paper1/RayComparison.lean
#print axioms Paper1.Tilted.sandwich
#print axioms Paper1.root_gap

-- Paper1/RayError.lean
#print axioms Paper1.ray_error

-- Paper1/RayShape.lean
#print axioms Paper1.ray_continuous
#print axioms Paper1.glue_continuous
#print axioms Paper1.ray_interface

-- Paper1/Roots.lean
#print axioms Paper1.two_roots

-- Paper1/Rotation.lean
#print axioms Paper1.signed_rotation

-- Paper1/SecondTangent.lean
#print axioms Paper1.Tilted.second_tangent

-- Paper1/Shear.lean
#print axioms Paper1.shear_monotone

-- Paper1/SpectralPath.lean
#print axioms Paper1.spectral_path

-- Paper1/Statements.lean
#print axioms Paper1.Mat
#print axioms Paper1.Plane
#print axioms Paper1.Isotropic
#print axioms Paper1.Homogeneous
#print axioms Paper1.RankOneConvex
#print axioms Paper1.Polyconvex
#print axioms Paper1.jac
#print axioms Paper1.MorreyQC
#print axioms Paper1.s
#print axioms Paper1.t
#print axioms Paper1.disk
#print axioms Paper1.DiskQC
#print axioms Paper1.TargetQCtoROC
#print axioms Paper1.TargetROCtoQC
#print axioms Paper1.TargetSuperNec
#print axioms Paper1.TargetSuperSuff
#print axioms Paper1.TargetQuadratic
#print axioms Paper1.TargetSubNec
#print axioms Paper1.TargetSubSuff
#print axioms Paper1.Target12
#print axioms Paper1.MainGoal

-- Paper1/Stationary.lean
#print axioms Paper1.strict_gain_of_minorant
#print axioms Paper1.radial_strict_min

-- Paper1/Subgradient.lean
#print axioms Paper1.support_sub_smooth
#print axioms Paper1.radial_gain

-- Paper1/Super.lean
#print axioms Paper1.TwoForms.pc
#print axioms Paper1.Regular.pc
#print axioms Paper1.super_suff
#print axioms Paper1.classification

-- Paper1/SupportDefs.lean
#print axioms Paper1.supportPlane
#print axioms Paper1.liftProfile
#print axioms Paper1.ray
#print axioms Paper1.continued
#print axioms Paper1.ray_difference

-- Paper1/Tangent.lean
#print axioms Paper1.tangentGap

-- Paper1/TangentPath.lean
#print axioms Paper1.tangent_stationary
#print axioms Paper1.tangent_lower

-- Paper1/TestCalculus.lean
#print axioms Paper1.qc_left
#print axioms Paper1.qc_scale

-- Paper1/Tilt.lean
#print axioms Paper1.tilt_selection

-- Paper1/TruncateKernel.lean
#print axioms Paper1.disk_excess_formula
#print axioms Paper1.kernel_restrict

-- Paper1/TwoForms.lean
#print axioms Paper1.SupportsAt.mirror
#print axioms Paper1.Regular.mirror_reg
#print axioms Paper1.MovedData
#print axioms Paper1.TwoForms
#print axioms Paper1.Regular.moved
#print axioms Paper1.Regular.choose

-- Paper1/Wave.lean
#print axioms Paper1.smooth_wave

-- Paper1/WeakBE.lean
#print axioms Paper1.SupportsAt
#print axioms Paper1.weakBE
