"use strict";
// Store the proof of each Boolean decision in a PLift field. Cut consumers
// rebuild the original semantic proof with the unchanged soundness theorem.
function liftedChunks(source) {
 const outerStart=source.indexOf("private structure Fact (s : State) : Prop where");
 const outerTerms=source.indexOf("private lemma p0",outerStart);
 const outerEnd=source.indexOf("theorem closed_44_71_0_",outerTerms);
 const innerStart=source.lastIndexOf("private structure Zero (s : ℕ) : Prop where");
 const innerTerms=source.indexOf("private lemma a0",innerStart);
 const innerEnd=source.indexOf("theorem closed_45_47_1_",innerTerms);
 if([outerStart,outerTerms,outerEnd,innerStart,innerTerms,innerEnd].some(i=>i<0) ||
   !(outerStart<outerTerms && outerTerms<outerEnd && outerEnd<innerStart))
   throw Error("Unexpected original closed-certificate layout");
 const finish = heartbeat => `by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats ${heartbeat} in decide +kernel`;
 const outer = `private abbrev AcceptedAt (s : State) (cursor : ℕ) (cuts : List Accepted) : Prop :=
  (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true

private structure Checked (s : State) where
  cursor : ℕ
  cuts : List Accepted
  passed : PLift (AcceptedAt s cursor cuts)

private def C (s : State) (cursor : ℕ) (cuts : List Accepted)
    (ok : PLift (AcceptedAt s cursor cuts) := ${finish(10000000)}) : Checked s :=
  ⟨cursor,cuts,ok⟩

private abbrev D (code : ℕ) := C (unpackState code)

private def A {s : State} (q : Checked s) : Accepted :=
  ⟨s,verifyPolicyChunk s q.cuts rowPolicy 0 q.cursor q.passed.down⟩

namespace Checkpoints

`;
 let outerCount=0;
 const o=source.slice(outerTerms,outerEnd).replace(/^private lemma (\w+) : (V|Fact) (0x[\da-f]+|\([^\n]+\)) := C (0x[\da-f]+|0) \[([^\]]*)\]$/gm,
  (_,n,ty,s,c,deps)=>{outerCount++;return "noncomputable def "+n+" := "+(ty==="V"?"D":"C")+" "+s+" "+c+" ["+deps+"]"});
 if(outerCount!==171||/^private lemma/m.test(o))throw Error("Lost an outer decision");
 const inner=`private abbrev ZeroPassed (s : ℕ) (cuts : List ZeroCut) : Prop :=
  (runZero (state (decode s)) cuts packet (decode s).prior (decode s).before).1 = true

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private structure CheckedZero (s : ℕ) where
  cuts : List ZeroCut
  passed : PLift (ZeroPassed s cuts)

private structure CheckedMixed (s : ℕ) where
  zs : List ZeroCut
  ps : List PositiveCut
  passed : PLift ((runM (decode s) zs ps).1 = true)

private def C (s : ℕ) (cuts : List ZeroCut)
    (ok : PLift (ZeroPassed s cuts) := ${finish(120000000)}) : CheckedZero s := ⟨cuts,ok⟩

private def M (s : ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : PLift ((runM (decode s) zs ps).1 = true) := ${finish(120000000)}) : CheckedMixed s := ⟨zs,ps,ok⟩

private def Z {s : ℕ} (h : CheckedZero s) : ZeroCut :=
  ⟨⟨state (decode s),verifyZeroChunk _ h.cuts packet (decode s).prior (decode s).before h.passed.down⟩,(decode s).after⟩

private def P {s : ℕ} (h : CheckedMixed s) : PositiveCut :=
  ⟨(decode s).root,verifyMixedChunk _ h.zs h.ps packet (decode s).prior (decode s).before h.passed.down,(decode s).after⟩

namespace Checkpoints

`;
 let innerCount=0;
 const i=source.slice(innerTerms,innerEnd).replace(/^private lemma (a\d+) : (Zero|Pos) (0x[\da-f]+) := (C|M) (.+)$/gm,
  (_,n,ty,code,fn,ds)=>{if((fn==="C")!==(ty==="Zero"))throw Error("Wrong cut type");innerCount++;return "noncomputable def "+n+" := "+fn+" "+code+" "+ds});
 if(innerCount!==2060||/^private lemma/m.test(i))throw Error("Lost a mixed-flow decision");
 const outerTail=source.slice(outerEnd,innerStart).replace(/cut(16[7-9]|170)\.proof/g,"(A Checkpoints.cut$1).proof");
 const innerTail=source.slice(innerEnd).replace("a2059.proof","(P Checkpoints.a2059).proof");
 return source.slice(0,outerStart)+outer+o+"end Checkpoints\n\n"+outerTail+inner+i+"end Checkpoints\n\n"+innerTail;
}
module.exports={liftedChunks};
