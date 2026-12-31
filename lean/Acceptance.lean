import Limits
import Line
import Arithmetic
import Endpoints
import Projection
import Models
import Conics

namespace Spectrum.Check

theorem coefficientDescent : DescentClaim := descendSquare
theorem markedParameters : MarkClaim := recoverMark
theorem moduli : SimilarityClaim := similarityIndex
theorem quintic : InverseClaim := inverseGraph
theorem cubic : EigenClaim := eigenvalues
theorem sharedRoot : SameClaim := sameCircle
theorem twoCircles : CoverClaim := lineCover
theorem spectrumFromFamilies : SpectrumClaim := fromFamilies
theorem specialization : LimitClaim := atLimit
theorem oddPlaces : BranchClaim := atBranches
theorem extraPoint : ExtraClaim := noExtra
theorem sharpDegrees : Image.ImageClaim := Image.degrees
theorem twoExamples : BothModels := models
theorem gramStep : GramClaim := gram
theorem movingDivisor : MovingClaim := moving
theorem localZeros : LocalClaim := atZero
theorem halfDegree : RowClaim := countRow
theorem distinctParity : ParityClaim := distinctMarks
theorem basisStep : SpanClaim := fullRank
theorem doubleDivisor : PencilFactor := lineFactor
theorem spectrumFromJets : BridgeClaim := fromLocalData
theorem roots : TowerClaim := tower
theorem pencilExit : PencilClaim := pencil
theorem polarExit : ExteriorClaim := externalPole
theorem conditionalSpectrum : ReductionClaim := reduceDegree
theorem coordinates : ModelsClaim := noBaseAndNorm
theorem distances : ChordClaim := polarSquares
theorem degrees : DegreeClaim := coprimeDegrees
theorem orthogonality : ApolarClaim := apolar
theorem cubicTrace : TraceClaim := bezoutTrace
theorem simpleRoot : MixedClaim := mixed

#print axioms coefficientDescent
#print axioms markedParameters
#print axioms moduli
#print axioms quintic
#print axioms cubic
#print axioms sharedRoot
#print axioms twoCircles
#print axioms spectrumFromFamilies
#print axioms specialization
#print axioms oddPlaces
#print axioms extraPoint
#print axioms sharpDegrees
#print axioms twoExamples
#print axioms gramStep
#print axioms movingDivisor
#print axioms localZeros
#print axioms halfDegree
#print axioms distinctParity
#print axioms basisStep
#print axioms doubleDivisor
#print axioms spectrumFromJets
#print axioms roots
#print axioms pencilExit
#print axioms polarExit
#print axioms conditionalSpectrum
#print axioms coordinates
#print axioms distances
#print axioms degrees
#print axioms orthogonality
#print axioms cubicTrace
#print axioms simpleRoot
#print axioms Spectrum.collision

end Spectrum.Check
