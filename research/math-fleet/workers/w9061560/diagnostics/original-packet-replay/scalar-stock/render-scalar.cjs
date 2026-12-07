"use strict";
function renderScalar(lean,bridge){
 const anchor="private def packet : Nat → Nat → (Nat × Nat) → Bool × Nat";
 const before="      let g := Nat.land (Nat.shiftRight tape 1) 7\n";
 const old="(reject6 218 g 4 2 2 2 2 2 7 h c s, Nat.shiftRight x width)", fresh="((scalarCollect (h + 1) c s).1, Nat.shiftRight x width)";
 const proof="      exact reject6_sound (by decide) ok";
 for(const x of [anchor,before,old,proof])if(lean.split(x).length!==2)throw Error("Original proof ABI differs");
 const s=lean.replace(anchor,bridge+anchor).replace(before,"").replace(old,fresh).replace(proof,"      exact scalarCollect_sound _ _ _ ok");
 const begin=s.indexOf("def reject6 ("),end=s.indexOf("def ClosedState (",begin),x=s.indexOf("lemma active_step {",end),y=s.indexOf("lemma branch {",x);
 if(begin<0||end<=begin||x<=end||y<=x)throw Error("Could not isolate the superseded packed evaluator");
 return s.slice(0,begin)+s.slice(end,x)+s.slice(y);
}
module.exports=renderScalar;
