module
public import Viramelis_II_RawReductionRun

@[expose] public section
namespace ViramelisII.ReductionPolynomial
noncomputable section
open Polynomial
abbrev P := Polynomial Nat

def wireP (N : P) := 5+4*N+2*((N+1)*(N+2))
def regP (N : P) := 6*wireP N+2*N+6
def endpointP (N : P) := 4*regP N
def valueP (N : P) := wireP N+endpointP N+3

def VP (B : P) := B*(3*B+1)
def FP (B : P) := B*(4*B)
def AP (B : P) := B*(9*(B+1)+2)
def RencP (B : P) := B*(6*(B+1)+1)
def VencP (B : P) := VP B*(3*(B+1)+1)
def FencP (B : P) := FP B*(3*(B+1)+1)
def HoutP (B : P) := 2*VP B+FP B+3
def FoutP (B : P) := HoutP B+FP B*(2*(VP B+1))
def RoutP (B : P) := FoutP B+B*(4*(VP B+1)+2)
def CP (B : P) := 2*AP B+VencP B+9*(B+1)+RoutP B+VP B+2
def EP (B : P) := 8*(2*B+5)+13*AP B+12*B+5*VencP B+5*(CP B+1)+66
def rowBP (B : P) := 12*B+31+4*EP B
def normP (L : P) := L*(9*L+14)+7
def passP (w n : P) := (n+1)*(2*w+2*n+8)+2*(n+1)
def wireTimeP (W L : P) := 14*L+3*W+7*(passP W L+1)+23
def physicalP (B : P) :=
  AP B+4+B*wireTimeP B (AP B)+normP (RencP B)+normP (VencP B)+normP (FencP B)
def serialP (B : P) :=
  1+(7*AP B+9)+(7*VencP B+2*FencP B+VP B+FP B+23)+
  (FP B*(40*B+10*VencP B+100)+2)+(B*rowBP B+2)+RoutP B+2
def preparedSerialP (N : P) := physicalP (valueP N)+serialP (valueP N)+2
def registryP (B : P) := B*(220*B+450)+B*(500*B+1000)+B*(420*B+850)+1000*B+2000
def registrySerialP (N : P) := registryP (valueP N)+preparedSerialP N+2

def markCapP (n next : P) := 4+2*n+next+2*((n+1)*(n+2))
def perMarkP (n B : P) := 2000000*(B+1)+(n+2)*(12*B+30)+16*B+100
def markTimeP (n next : P) :=
  let B := markCapP n next
  2*(2000000*(B+1)+(n+1)*perMarkP n B+3)+1
def rankTimeP (H : P) := 2*H+4*H+8+(H*(2*H+5)+3)+(3*(H*(H+1))+5)+1
def prepP (N : P) := 2*(5+4*N)+6+1+markTimeP N (5+4*N)+rankTimeP (wireP N)+
    2*((N+1)*(wireP N+1))+5
def preparedCompilerP (N : P) := prepP N+registrySerialP N+2
def sourcePreparedP (N : P) := 200*(N+1)^2+preparedCompilerP N+2
def rawP (N : P) := 11*N+27+sourcePreparedP N

theorem eval_wire (n : Nat) (N : P) : (wireP N).eval n=SourceValueBounds.sourceWireB (N.eval n) := by
  simp [wireP,SourceValueBounds.sourceWireB]
theorem eval_value (n : Nat) (N : P) : (valueP N).eval n=SourceValueBounds.sourceValueB (N.eval n) := by
  simp [valueP,endpointP,regP,eval_wire,SourceValueBounds.sourceValueB,SourceValueBounds.sourceEndpointB,SourceValueBounds.sourceRegB]
theorem eval_physical (n : Nat) (B : P) : (physicalP B).eval n=PhysicalSerializeBounds.physicalB (B.eval n) := by
  simp [physicalP,AP,wireTimeP,passP,normP,RencP,VencP,FencP,VP,FP,
    PhysicalSerializeBounds.physicalB,PhysicalSerializeBounds.A,AllPhysicalTM2.wireBudget,PathEmitTM2.passBound,
    PhysicalSerializeBounds.norm,PhysicalSerializeBounds.Renc,PhysicalSerializeBounds.Venc,PhysicalSerializeBounds.Fenc,
    PhysicalSerializeBounds.V,PhysicalSerializeBounds.F]
theorem eval_serial (n : Nat) (B : P) : (serialP B).eval n=PhysicalSerializeBounds.serialB (B.eval n) := by
  simp [serialP,AP,VencP,FencP,VP,FP,rowBP,EP,CP,RoutP,FoutP,HoutP,
    PhysicalSerializeBounds.serialB,PhysicalSerializeBounds.A,PhysicalSerializeBounds.Venc,PhysicalSerializeBounds.Fenc,
    PhysicalSerializeBounds.V,PhysicalSerializeBounds.F,PhysicalSerializeBounds.rowB,PhysicalSerializeBounds.E,
    PhysicalSerializeBounds.C,PhysicalSerializeBounds.Rout,PhysicalSerializeBounds.Fout,PhysicalSerializeBounds.Hout]
theorem eval_registry (n : Nat) (N : P) : (registrySerialP N).eval n=RegistrySerializeTM2.poly (N.eval n) := by
  simp [registrySerialP,registryP,preparedSerialP,eval_value,eval_physical,eval_serial,
    RegistrySerializeTM2.poly,PreparedSerializePoly.poly,RegistrySerializeTM2.registryPoly]
theorem eval_prep (n : Nat) (N : P) : (prepP N).eval n=PrepareDataTM2.prepBudget (N.eval n) := by
  simp [prepP,markTimeP,markCapP,perMarkP,rankTimeP,eval_wire,PrepareDataTM2.prepBudget,PrepareDataTM2.markBudget,
    AllMarksTM2.B,AllMarksTM2.markBudget,MarkBankLoopTM2.perMark,PrepareDataTM2.rankBudget]
theorem eval_raw (n : Nat) : (rawP X).eval n=RawReductionTM2.poly n := by
  simp [rawP,sourcePreparedP,preparedCompilerP,eval_prep,eval_registry,
    RawReductionTM2.poly,SourcePreparedTM2.poly,PreparedCompilerTM2.poly]
#print axioms eval_raw
end
end ViramelisII.ReductionPolynomial
