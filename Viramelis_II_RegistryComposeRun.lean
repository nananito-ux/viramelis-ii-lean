module
public import Viramelis_II_RegistryComposeMachineTM2

@[expose] public section
namespace ViramelisII.RegistryComposeMachineTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks (NumericGate)
open RegistryRowMachineTM2 (registryData annData)
open RegistryComposeSpec (regParts annParts)
open RecordLookupTM2 (records)
open RecordEncoding (key registryFields)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)

def initial (ws : List Nat) (gs : List NumericGate) (zs os : List Nat) (outID : Nat) : Frame :=
 ⟨AllPhysicalTM2.wireInputs ws,GateEmitTM2.accumulation gs [],
   AllPhysicalTM2.wireInputs zs,AllPhysicalTM2.wireInputs os,[],[],0,0,outID,fun _=>0⟩
def final (ws : List Nat) (gs : List NumericGate) (zs : List Nat) (outID w : Nat)
    (G : GateReadTM2.R→Nat) (m : Option (Nat × Bool) → Nat) : Frame :=
 ⟨[],[],[],[],(regParts ws gs outID zs).reverse,(annParts m ws gs outID zs).reverse,w,zs.length,outID,G⟩
def budget (ws : List Nat) (gs : List NumericGate) (zs : List Nat) (B : Nat) :=
  ws.length*(220*B+450)+gs.length*(500*B+1000)+zs.length*(420*B+850)+1000*B+2000

theorem all_run (ws : List Nat) (gs : List NumericGate) (zs os : List Nat) (outID B : Nat)
    (m : Option (Nat × Bool) → Nat) (hout : outID≤B) (hb : 3≤B) (hws : ∀ w∈ws,w≤B)
    (hgs : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B)
    (hl : zs.length=os.length) (hL : zs.length≤B) (hz : ∀ x∈zs,x≤B) (ho : ∀ x∈os,x≤B)
    (hm0 : m none=3)
    (hmz : ∀ j (hj:j<zs.length),m (some (j,false))=zs[j])
    (hmo : ∀ j (hj:j<os.length),m (some (j,true))=os[j]) :
    ∃ t w G, t≤budget ws gs zs B ∧ w≤B ∧ (∀ r,G r≤B) ∧
      Steps (Turing.TM2.step program) t
        (state (rowStart .control) (initial ws gs zs os outID))
        (state .done (final ws gs zs outID w G m)) := by
  let f0 := initial ws gs zs os outID
  obtain ⟨a,Aa,A⟩ := row_stage .control f0 m B trivial (by simp [f0,initial]) (by simp [f0,initial]) hb
  let f1 := {f0 with rs:=(registryData .control 0 0).reverse,es:=(annData .control 0 0 m).reverse}
  have A' : Steps (Turing.TM2.step program) a (state (rowStart .control) f0) (state (.guard .start) f1) := by
    simpa [f0,f1,initial,mode,rowEnd] using A
  obtain ⟨b,v,Bb,hv,H⟩ := guard_stage f1 ws m B rfl (by simp [f1,f0,initial]) hws (by simp [f1,f0,initial]) hb
  let f2 := {f1 with wires:=[],w:=v,rs:=(GuardPassTM2.allRegistry ws).reverse++f1.rs, es:=(GuardPassTM2.allAnn m ws).reverse++f1.es}
  obtain ⟨c,G,Cc,hG,C⟩ := gate_stage f2 gs m B rfl (by intro r; exact Nat.zero_le _) hgs (by omega)
  let f3 := {f2 with gates:=[],G:=G,rs:=(GateRelationPassTM2.allRegistry gs.reverse).reverse++f2.rs, es:=(GateRelationPassTM2.allAnn m gs.reverse).reverse++f2.es}
  have D := reset_stage false f3
  let f4 := {f3 with w:=outID}
  obtain ⟨e,Ee,E⟩ := row_stage .output f4 m B trivial hout (by simp [f4,f3,f2,f1,f0,initial]) hb
  let f5 := {f4 with rs:=(registryData .output outID 0).reverse++f4.rs, es:=(annData .output outID 0 m).reverse++f4.es}
  have E' : Steps (Turing.TM2.step program) e (state (rowStart .output) f4) (state (.reset true (.run .clear)) f5) := by exact E
  have F := reset_stage true f5
  let f6 := {f5 with w:=3}
  obtain ⟨g,Gg,Q⟩ := row_stage .noneMark f6 m B hm0 hb (by simp [f6,f5,f4,f3,f2,f1,f0,initial]) hb
  let f7 := {f6 with rs:=(registryData .noneMark 3 0).reverse++f6.rs, es:=(annData .noneMark 3 0 m).reverse++f6.es}
  obtain ⟨h,w,Hh,hw,L⟩ := mark_stage f7 zs os m B rfl rfl hl hz ho (by simpa [f7,f6,f5,f4,f3,f2,f1,f0,initial] using hmz)
    (by simpa [f7,f6,f5,f4,f3,f2,f1,f0,initial] using hmo) hb (by simpa [f7,f6,f5,f4,f3,f2,f1,f0,initial] using hL) hb
  have T := (((((((A'.thenDo H).thenDo C).thenDo D).thenDo E').thenDo F).thenDo Q).thenDo L)
  refine ⟨a+b+c+(v+2*outID+6)+e+(outID+12)+g+h,w,G,?_,hw,hG,?_⟩
  · dsimp [budget,f3,f2,f1,f0,initial,f5,f4] at *
    omega
  · simpa [f7,f6,f5,f4,f3,f2,f1,f0,initial,final,regParts,annParts,List.reverse_append,List.append_assoc] using T

theorem registry_run (n : Nat) (ws : List Nat) (gs : List NumericGate) (zs os : List Nat) (outID B : Nat)
    (m : Option (Nat × Bool) → Nat) (hout : outID≤B) (hb : 3≤B) (hws : ∀ w∈ws,w≤B)
    (hgs : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B)
    (hl : zs.length=os.length) (hn : zs.length=n+1) (hL : zs.length≤B)
    (hz : ∀ x∈zs,x≤B) (ho : ∀ x∈os,x≤B) (hm0 : m none=3)
    (hmz : ∀ j (hj:j<zs.length),m (some (j,false))=zs[j])
    (hmo : ∀ j (hj:j<os.length),m (some (j,true))=os[j]) :
    let rs := NumericRegistry.registry n (NumericRegistry.rawRelations ws gs 0 1 3 outID)
    ∃ t w G, t≤budget ws gs zs B ∧
      Steps (Turing.TM2.step program) t
        (state (rowStart .control) (initial ws gs zs os outID))
        (state .done ⟨[],[],[],[],
          (records (rs.map (key registryFields))).reverse,
          (rows (annotated (NumericRegistry.pair 0 2 m) (NumericGraph.endpoints rs))).reverse,
          w,n+1,outID,G⟩) := by
  obtain ⟨t,w,G,ht,_,_,H⟩ := all_run ws gs zs os outID B m hout hb hws hgs hl hL hz ho hm0 hmz hmo
  refine ⟨t,w,G,ht,?_⟩
  simpa [final,RegistryComposeSpec.regParts_agree n ws gs outID zs hn,
      RegistryComposeSpec.annParts_agree n m ws gs outID zs hn,hn] using H

#print axioms registry_run
end ViramelisII.RegistryComposeMachineTM2
