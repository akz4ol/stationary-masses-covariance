import Mathlib.Data.Complex.Basic
import Actual
import Adapt
import Aggregate
import ArcCost
import ArcCover
import ArcPatch
import ArcTotal
import ArcWidth
import ArchDet
import AuxPoly
import Avoid
import AxisCoeff
import AxisCover
import AxisDegree
import AxisFactors
import AxisPatch
import AxisZoom
import Birational
import Bounds
import BranchData
import Budget
import BuildLine
import Census
import Certified
import Chart
import Clearing
import Combo
import Compare
import ConicFit
import ConicForm
import ConicHeight
import ConicSpecial
import ConicSplit
import Contact
import ContactAxis
import ContactBad
import ContactBoundary
import ContactBundle
import ContactCheck
import ContactClear
import ContactCoeff
import ContactFamily
import ContactForm
import ContactFrame
import ContactGrid
import ContactGuard
import ContactInterpolation
import ContactMask
import ContactMinor
import ContactNodes
import ContactPath
import ContactPerm
import ContactPoints
import ContactProduct
import ContactRoots
import ContactSafe
import ContactSample
import ContactSlice
import ContactSlopes
import ContactSym
import ContactTable
import ContactTags
import ContactTotal
import ContactUnique
import ContactVanish
import ContactVieta
import ContactWitness
import Coordinates
import Cover
import CriticalCost
import CurveCover
import CurvePrime
import CurveSize
import CurveTotal
import Diagonal
import Directions
import DivisorGrowth
import DropAffine
import DropCount
import Elimination
import Extension
import FactorImages
import Family
import Fiber
import FiniteClass
import Five
import FixedChart
import FixedGroup
import FixedValue
import FullGroup
import GenericGroup
import GenericValue
import GramClass
import GramGap
import GramGlobal
import GramPlane
import Grid143
import GridBad
import GridDen
import GridGrowth
import GridLift
import GridPoints
import GridRemainder
import GridRoot
import GridSize
import GridSlice
import GridSurface
import GridTotal
import Half
import HalfDegree
import HalfExact
import HalfFourth
import HalfOrder
import HalfRad
import HeightBox
import HilbertSet
import ImplicitLift
import IntegralRoots
import Interior
import InteriorDegree
import Interp
import Jet
import JetDet
import JetMap
import JetRoot
import Lift
import LiftDense
import LiftOne
import LiftPatch
import LiftPeel
import LiftScale
import LiftSlice
import LiftTarget
import LiftTotal
import LineArc
import LineBase
import LineCross
import LineDual
import LineForm
import LineHeight
import LineMany
import LineOffsets
import LinePlane
import LinearNet
import LinkValue
import LocalCurve
import LocalExpansion
import LocalGroup
import LocalSlice
import Lower
import ManyCurve
import ManyPrimes
import Maximal
import Minimal
import Net
import NewtonStep
import NormBox
import NormUniform
import OddContact
import OddNormal
import OddSigns
import OddSpan
import OddUnique
import OpenImages
import OpenRegion
import Optimizer
import Optimum
import Orbit
import Packing
import Pairs
import ParaChart
import ParaClass
import ParaMap
import ParaPrimitive
import ParaSplit
import ParaSquare
import PathCases
import PathChart
import PathCount
import PathDrop
import PathModel
import PathPencil
import PathRecover
import PathSeptic
import PathSupport
import PencilData
import PencilSpan
import PhyLean.Chain
import PhyLean.Covariance
import PhyLean.CovarianceScope
import PhyLean.Deformation
import PhyLean.DeformedChain
import PhyLean.Design
import PhyLean.Exchange
import PhyLean.Gap
import PhyLean.InversePositive
import PhyLean.InverseSpectrum
import PhyLean.MatrixBound
import PhyLean.MatrixSharp
import PhyLean.MatrixSpectrum
import PhyLean.MatrixTrial
import PhyLean.NegativeAttainment
import PhyLean.NegativeCertificate
import PhyLean.NegativeCharts
import PhyLean.NegativeProgram
import PhyLean.NegativeRoots
import PhyLean.NegativeSharp
import PhyLean.NegativeThree
import PhyLean.NegativeUniversal
import PhyLean.Profile
import PhyLean.Reversible
import PhyLean.Robustness
import PhyLean.RootIsolation
import PhyLean.Septic
import PhyLean.ShapeProfile
import PhyLean.SharpPath
import PhyLean.Shooting
import PhyLean.Stieltjes
import PhyLean.Swap
import PhyLean.Weighted
import Planar
import PlaneBlocks
import PlaneCost
import PlaneCount
import PlaneFiber
import PlaneHeight
import PlaneIntersection
import PlaneLift
import PlaneNormal
import PlanePerm
import PlanePrimitive
import PlaneSteps
import PlaneSum
import PlaneTotal
import Prime11
import Prime13
import Prime47
import Primes
import ProjectAvoid
import ProjectCost
import ProjectCount
import ProjectCurve
import ProjectCut
import ProjectDerivative
import ProjectField
import ProjectFit
import ProjectIntersection
import ProjectJet
import ProjectLift
import ProjectMod
import ProjectPatch
import ProjectPowers
import ProjectPrimes
import ProjectRows
import ProjectScale
import ProjectSigns
import ProjectSmall
import ProjectSparse
import ProjectUniform
import ProjectWeight
import Publication
import QuadPatch
import QuadPeriod
import QuadStep
import QuadSurface
import QuadTotal
import Quotient
import Radical
import RationalChart
import RationalDensity
import RationalEnds
import RationalValue
import Rays
import RectAssoc
import RectClass
import RectCount
import RectCross
import RectDegree
import RectEval
import RectFit
import RectSlope
import Reduction
import Rescale
import Residual
import Residue
import Residues
import RichClass
import RichPatch
import RigidityDegree
import RootFrame
import ScopeTest
import SevenDirections
import Shear
import ShearCount
import ShortDiff
import SimpleTangent
import SimpleTrace
import Slice
import SmallKernel
import SpanLine
import SpecialLine
import SpecialTotal
import Specialize
import Stable
import StationaryAuxiliary
import StationaryBase
import StationaryTangent
import SubsetOrbit
import SurfaceBound
import SurfaceDet
import SurfaceRelation
import Swap
import SymRes
import Tangent
import Tiles
import TraceAction
import TraceBarrier
import TraceBase
import TraceCount
import TraceFamily
import TraceGeneric
import TraceIrred
import TracePlane
import TraceRoot
import TraceScale
import TraceSlice
import TraceSym
import TraceUnscale
import Transfer
import TransitiveTrace
import Universal
import ValueTests
import ValueTransfer
import Values
import Vertical
import WeightedCost
import WeightedLift
import Weights
import Witness
import Wronskian
#check PhyLean.Reversible.minimum
#print axioms PhyLean.Reversible.minimum
#check PhyLean.Reversible.negative_sharp
#print axioms PhyLean.Reversible.negative_sharp
#check PhyLean.Reversible.universal_degree
#print axioms PhyLean.Reversible.universal_degree
#check StationaryBase.support
#print axioms StationaryBase.support
#check HalfMass.cubic
#print axioms HalfMass.cubic
#check HalfMass.exactCubic
#print axioms HalfMass.exactCubic
#check HalfMass.residual
#print axioms HalfMass.residual
#check PhyLean.Reversible.half_degree
#print axioms PhyLean.Reversible.half_degree
#check LowRad.sharp
#print axioms LowRad.sharp
#check HalfMass.lower
#print axioms HalfMass.lower
#check HalfMass.localTheta
#print axioms HalfMass.localTheta
#check HalfMass.septicLower
#print axioms HalfMass.septicLower
#check HalfMass.recoverDegree
#print axioms HalfMass.recoverDegree
#check HalfMass.reduce
#print axioms HalfMass.reduce
#check FixedMass.noBase
#print axioms FixedMass.noBase
#check FixedMass.rank
#print axioms FixedMass.rank
#check FixedMass.full
#print axioms FixedMass.full
#check Sectional.recover
#print axioms Sectional.recover
#check Sectional.simpleTangent
#print axioms Sectional.simpleTangent
#check Sectional.buildLine
#print axioms Sectional.buildLine
#check SevenPencil.lineS7
#print axioms SevenPencil.lineS7
#check FixedMass.basis
#print axioms FixedMass.basis
#check FixedMass.fixedChart
#print axioms FixedMass.fixedChart
#check FixedMass.geometric
#print axioms FixedMass.geometric
#check FixedMass.valueGroup
#print axioms FixedMass.valueGroup
#check HalfMass.imageUnion
#print axioms HalfMass.imageUnion
#check HalfMass.stableSet
#print axioms HalfMass.stableSet
#check HalfMass.orbitSize
#print axioms HalfMass.orbitSize
#check HalfMass.openBound
#print axioms HalfMass.openBound
#check TraceSeven.traceBound
#print axioms TraceSeven.traceBound
#check TraceSeven.sliceIrred
#print axioms TraceSeven.sliceIrred
#check TraceSeven.integralCover
#print axioms TraceSeven.integralCover
#check TraceSeven.gridRoot
#print axioms TraceSeven.gridRoot
#check TraceSeven.heights
#print axioms TraceSeven.heights
#check TraceSeven.totalBound
#print axioms TraceSeven.totalBound
#check NormCount.count
#print axioms NormCount.count
#check NormCount.uniform
#print axioms NormCount.uniform
#check TraceSeven.specialReduction
#print axioms TraceSeven.specialReduction
#check TraceSeven.arcReduction
#print axioms TraceSeven.arcReduction
#check TraceSeven.denseReduction
#print axioms TraceSeven.denseReduction
#check TraceSeven.DenseSlice.support
#print axioms TraceSeven.DenseSlice.support
#check TraceSeven.curveReduction
#print axioms TraceSeven.curveReduction
#check TraceSeven.paraNecessary
#print axioms TraceSeven.paraNecessary
#check TraceSeven.Contact.sliceBound
#print axioms TraceSeven.Contact.sliceBound
#check TraceSeven.Check.sampleWitness
#print axioms TraceSeven.Check.sampleWitness
#check TraceSeven.Contact.descent
#print axioms TraceSeven.Contact.descent
#check TraceSeven.Projective.uniform
#print axioms TraceSeven.Projective.uniform
#check HalfMass.globalSharp
#print axioms HalfMass.globalSharp
#check HalfMass.localSharp
#print axioms HalfMass.localSharp
#check TraceSeven.Projective.sharp
#print axioms TraceSeven.Projective.sharp
#check TraceSeven.Contact.planeReduction
#print axioms TraceSeven.Contact.planeReduction
#check TraceSeven.Contact.goodSlice
#print axioms TraceSeven.Contact.goodSlice
#check TraceSeven.Contact.parabolaBound
#print axioms TraceSeven.Contact.parabolaBound
#check TraceSeven.Contact.guardExists
#print axioms TraceSeven.Contact.guardExists
#check HeightDet.LiftWeight.pathCount
#print axioms HeightDet.LiftWeight.pathCount
#check TraceSeven.Lattice.sharpOfUniform
#print axioms TraceSeven.Lattice.sharpOfUniform
#check PhyLean.Reversible.sharp
#print axioms PhyLean.Reversible.sharp
#check PhyLean.Reversible.singular_sharp
#print axioms PhyLean.Reversible.singular_sharp
#check PhyLean.Reversible.feasible_compact
#print axioms PhyLean.Reversible.feasible_compact
#check PhyLean.Reversible.loss_lift
#print axioms PhyLean.Reversible.loss_lift
#check PhyLean.Reversible.approximate
#print axioms PhyLean.Reversible.approximate
#check PhyLean.Reversible.nontrivial_tangent_degree
#print axioms PhyLean.Reversible.nontrivial_tangent_degree
#check PhyLean.Reversible.rational_face
#print axioms PhyLean.Reversible.rational_face
#check PhyLean.Reversible.rational_positive
#print axioms PhyLean.Reversible.rational_positive
#check PhyLean.Reversible.root_formula
#print axioms PhyLean.Reversible.root_formula
#check PhyLean.Reversible.critical_of_equal
#print axioms PhyLean.Reversible.critical_of_equal
#check PhyLean.Reversible.score_gradient
#print axioms PhyLean.Reversible.score_gradient
#check PhyLean.Reversible.score_moments
#print axioms PhyLean.Reversible.score_moments
#check PhyLean.Reversible.score_relations
#print axioms PhyLean.Reversible.score_relations
#check PhyLean.Reversible.three_identities
#print axioms PhyLean.Reversible.three_identities
#check PhyLean.Reversible.three_eliminate
#print axioms PhyLean.Reversible.three_eliminate
#check PhyLean.Reversible.septic_critical
#print axioms PhyLean.Reversible.septic_critical
#check PhyLean.Reversible.septic_formula
#print axioms PhyLean.Reversible.septic_formula
#check PhyLean.Reversible.projective_cover
#print axioms PhyLean.Reversible.projective_cover
#check PhyLean.Reversible.chart_zero_iff
#print axioms PhyLean.Reversible.chart_zero_iff
#check PhyLean.Reversible.half_slope
#print axioms PhyLean.Reversible.half_slope
#check PhyLean.Reversible.half_interior
#print axioms PhyLean.Reversible.half_interior
#check PhyLean.Reversible.half_candidate
#print axioms PhyLean.Reversible.half_candidate
#check PositiveRegion.isOpen_region
#print axioms PositiveRegion.isOpen_region
#check AuditScope.inside
#print axioms AuditScope.inside
#check NormCount.exceptionalShape
#print axioms NormCount.exceptionalShape
#check NormCount.Form.liftNorm
#print axioms NormCount.Form.liftNorm
#check PhyLean.Reversible.septic_zero_iff
#print axioms PhyLean.Reversible.septic_zero_iff
#check PhyLean.Reversible.septic_directions
#print axioms PhyLean.Reversible.septic_directions
#check PhyLean.Reversible.seven_directions
#print axioms PhyLean.Reversible.seven_directions
#check GenericSeven.six
#print axioms GenericSeven.six
#check GenericSeven.repeated
#print axioms GenericSeven.repeated
#check GenericSeven.link
#print axioms GenericSeven.link
#check PhyLean.Reversible.critical_quotient
#print axioms PhyLean.Reversible.critical_quotient
#check PhyLean.Reversible.interior_bound
#print axioms PhyLean.Reversible.interior_bound
#check PhyLean.Reversible.interior_witness
#print axioms PhyLean.Reversible.interior_witness
#check PhyLean.Reversible.tangent_case
#print axioms PhyLean.Reversible.tangent_case
#check PhyLean.Reversible.attained_below
#print axioms PhyLean.Reversible.attained_below
#check PhyLean.Reversible.moment_floor
#print axioms PhyLean.Reversible.moment_floor
#check PhyLean.Reversible.loss_nonneg
#print axioms PhyLean.Reversible.loss_nonneg
#check PhyLean.Reversible.constant_of_loss
#print axioms PhyLean.Reversible.constant_of_loss
#check PhyLean.Reversible.harmonic_identity
#print axioms PhyLean.Reversible.harmonic_identity
#check PositiveRegion.joint
#print axioms PositiveRegion.joint
#check AuditScope.scaling
#print axioms AuditScope.scaling
#check AuditScope.rationalOptimum
#print axioms AuditScope.rationalOptimum
#check FixedMass.scale
#print axioms FixedMass.scale
#check FixedMass.linearNet
#print axioms FixedMass.linearNet
#check TraceSeven.surfaces
#print axioms TraceSeven.surfaces
#check NormCount.fitSix
#print axioms NormCount.fitSix
#check NormCount.curveBound
#print axioms NormCount.curveBound
#check NormCount.Form.split
#print axioms NormCount.Form.split
#check NormCount.Form.path
#print axioms NormCount.Form.path
#check TraceSeven.dropCount
#print axioms TraceSeven.dropCount
#check TraceSeven.lineHit
#print axioms TraceSeven.lineHit
#check TraceSeven.triage
#print axioms TraceSeven.triage
#check TraceSeven.Contact.codeBound
#print axioms TraceSeven.Contact.codeBound
#check TraceSeven.Contact.arcBound
#print axioms TraceSeven.Contact.arcBound
#check TraceSeven.Contact.oneAxis
#print axioms TraceSeven.Contact.oneAxis
#check TraceSeven.Contact.frameAxis
#print axioms TraceSeven.Contact.frameAxis
#check TraceSeven.Contact.safeSlope
#print axioms TraceSeven.Contact.safeSlope
#check TraceSeven.Contact.certExists
#print axioms TraceSeven.Contact.certExists
#check TraceSeven.Check.boundaryNonzero
#print axioms TraceSeven.Check.boundaryNonzero
#check TraceSeven.Check.verified
#print axioms TraceSeven.Check.verified
#check TraceSeven.Lattice.planeCount
#print axioms TraceSeven.Lattice.planeCount
#check TraceSeven.Lattice.incidences
#print axioms TraceSeven.Lattice.incidences
#check TraceSeven.Lattice.atNormal
#print axioms TraceSeven.Lattice.atNormal
#check TraceSeven.Lattice.cloudBound
#print axioms TraceSeven.Lattice.cloudBound
#check TraceSeven.Projective.monRelation
#print axioms TraceSeven.Projective.monRelation
#check TraceSeven.Projective.Chart.rank
#print axioms TraceSeven.Projective.Chart.rank
#check TraceSeven.Projective.Chart.outside
#print axioms TraceSeven.Projective.Chart.outside
#check TraceSeven.Projective.nonzeroCut
#print axioms TraceSeven.Projective.nonzeroCut
#check TraceSeven.Projective.sparseChart
#print axioms TraceSeven.Projective.sparseChart
#check TraceSeven.Projective.primeBound
#print axioms TraceSeven.Projective.primeBound
#check TraceSeven.Projective.projectDet
#print axioms TraceSeven.Projective.projectDet
#check TraceSeven.Projective.fromEquation
#print axioms TraceSeven.Projective.fromEquation
#check TraceSeven.Projective.fromSparse
#print axioms TraceSeven.Projective.fromSparse
#check TraceSeven.Projective.adaptSeven
#print axioms TraceSeven.Projective.adaptSeven
#check TraceSeven.Projective.Rows.bound
#print axioms TraceSeven.Projective.Rows.bound
#check PositiveRegion.interior
#print axioms PositiveRegion.interior
#check PositiveRegion.coords
#print axioms PositiveRegion.coords
#check PositiveRegion.low
#print axioms PositiveRegion.low
#check PhyLean.Reversible.swap_formula
#print axioms PhyLean.Reversible.swap_formula
#check PhyLean.Reversible.swap_radical
#print axioms PhyLean.Reversible.swap_radical
#check FixedMass.fixedDegree
#print axioms FixedMass.fixedDegree
#check HalfMass.diff1
#print axioms HalfMass.diff1
#check HalfMass.diff2
#print axioms HalfMass.diff2
#check HeightCount.mem_points
#print axioms HeightCount.mem_points
#check HeightCount.enter
#print axioms HeightCount.enter
#check HeightCount.hypersurface
#print axioms HeightCount.hypersurface
#check TraceSeven.symmetricLift
#print axioms TraceSeven.symmetricLift
#check TraceSeven.rootsSub
#print axioms TraceSeven.rootsSub
#check TraceSeven.size
#print axioms TraceSeven.size
#check TraceSeven.planeGroup
#print axioms TraceSeven.planeGroup
#check TraceSeven.planeIrred
#print axioms TraceSeven.planeIrred
#check TraceSeven.rootSize
#print axioms TraceSeven.rootSize
#check TraceSeven.slicesSize
#print axioms TraceSeven.slicesSize
#check TraceSeven.sumGrid
#print axioms TraceSeven.sumGrid
#check TraceSeven.scaledObstruction
#print axioms TraceSeven.scaledObstruction
#check TraceSeven.paraPrimitive
#print axioms TraceSeven.paraPrimitive
#check TraceSeven.paraSquare
#print axioms TraceSeven.paraSquare
#check TraceSeven.Contact.through
#print axioms TraceSeven.Contact.through
#check TraceSeven.Contact.rescale
#print axioms TraceSeven.Contact.rescale
#check TraceSeven.Contact.tagUnique
#print axioms TraceSeven.Contact.tagUnique
#check TraceSeven.Contact.Cert.safe
#print axioms TraceSeven.Contact.Cert.safe
#check TraceSeven.Projective.chartCount
#print axioms TraceSeven.Projective.chartCount
#check TraceSeven.Projective.cubeCover
#print axioms TraceSeven.Projective.cubeCover
#check TraceSeven.Projective.approxGraph
#print axioms TraceSeven.Projective.approxGraph
#check TraceSeven.Projective.sizeCut
#print axioms TraceSeven.Projective.sizeCut
#check TraceSeven.Projective.onCut
#print axioms TraceSeven.Projective.onCut
#check HeightDet.truncated
#print axioms HeightDet.truncated
#check HeightDet.surfaceLoss
#print axioms HeightDet.surfaceLoss
#check HeightDet.surfaceBound
#print axioms HeightDet.surfaceBound
#check HeightDet.smoothCount
#print axioms HeightDet.smoothCount
#check HeightDet.planeCost
#print axioms HeightDet.planeCost
#check HeightDet.LiftWeight.wtBudget
#print axioms HeightDet.LiftWeight.wtBudget
#check HeightDet.LiftWeight.rectMod
#print axioms HeightDet.LiftWeight.rectMod

namespace Article
open HeightCount HilbertLocal PositiveRegion Finset
set_option maxHeartbeats 1500000

theorem regionIff (u : U) :
    u ∈ region ↔ (∀ i j, 0 < law u i j) ∧
      law u 0 0 + law u 1 1 < 2*u 2 ∧ mom u * invAvg u < avg u := by
  constructor
  · intro h
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.2.2.2⟩
  rintro ⟨pos,gap,tested⟩
  have a : 0 < u 0 := by
    have t : 0 < u 0-u 2-u 3 := pos 0 0
    linarith [show 0 < u 2 from pos 0 1, show 0 < u 3 from pos 0 2]
  have b : 0 < u 1 := by
    have t : 0 < u 1-u 2-u 4 := pos 1 1
    linarith [show 0 < u 2 from pos 0 1, show 0 < u 4 from pos 1 2]
  have c : 0 < 1-u 0-u 1 := by
    have t : 0 < 1-u 0-u 1-u 3-u 4 := pos 2 2
    linarith [show 0 < u 3 from pos 0 2, show 0 < u 4 from pos 1 2]
  refine ⟨?_,pos,gap,?_,?_,?_,tested⟩
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · norm_num [invAvg,Fin.sum_univ_succ,mass,test]
    linarith
  · norm_num [avg,Fin.sum_univ_succ,mass,test]
    linarith
  · norm_num [avg,invAvg,Fin.sum_univ_succ,mass,test]
    nlinarith only [mul_pos a b,mul_pos a c,mul_pos b c]

theorem heightIff {u : Point} (h : realPoint u ∈ region) (H : ℕ) :
    u ∈ points H ↔ ∃ d : ℕ, 1 ≤ d ∧ d ≤ H ∧ ∀ i, ∃ z : ℤ, (z:ℚ) = u i * d := by
  constructor
  · intro w
    obtain ⟨d,hd,m⟩ := mem_points.mp w
    obtain ⟨l,r⟩ := mem_Icc.mp hd
    have nd : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    refine ⟨d,l,r,fun i => ?_⟩
    obtain ⟨v,_,e⟩ := m i
    exact ⟨v,by simpa using (div_eq_iff nd).mp e⟩
  · rintro ⟨d,l,r,m⟩
    exact enter (d := d) (mem_Icc.mpr ⟨l,r⟩) (cube h) m

theorem positiveMass {a b c : ℝ} (t : a+b+c=1) (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (na : a ≠ 1/2) (nb : b ≠ 1/2) (nc : c ≠ 1/2) :
    FixedMass.Mass (a:ℂ) (b:ℂ) (c:ℂ) := by
  have h : FixedMass.Mass a b c := by
    refine ⟨t,pa.ne',pb.ne',pc.ne',(add_pos pa pb).ne',(add_pos pb pc).ne',
      (add_pos pc pa).ne',?_,?_,?_⟩
    · intro e; apply na; linarith
    · intro e; apply nb; linarith
    · intro e; apply nc; linarith
  exact h.map (algebraMap ℝ ℂ)
end Article

#check Article.regionIff
#print axioms Article.regionIff
#check Article.heightIff
#print axioms Article.heightIff
#check Article.positiveMass
#print axioms Article.positiveMass

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut count := 0
  for row in (← IO.FS.readFile "modules.tsv").splitOn "\n" do
    if row.isEmpty then continue
    let mod := ((row.splitOn "\t").headD "").toName
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    count := count+1
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if ci.isAxiom then throwError "local axiom {ci.name}"
      if !ci.isTheorem || checked.contains ci.name then continue
      let axs ← collectAxioms ci.name
      for a in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains a do
          throwError "unexpected dependency {a} for {ci.name}"
      checked := checked.insert ci.name
      IO.println s!"theorem {mod} {ci.name} {axs}"
  IO.println s!"PASS {count} modules and {checked.toList.length} theorem declarations"
