"use strict";
function withOptimalFuel(src) {
 const split=src.indexOf("namespace MathFleet.W114.Branch47Upper\n");
 if(split<0)throw Error("Missing the recorded 47 graph");
 let count=0,min=64;
 let tail=src.slice(split).replace(/(private lemma a\d+ : (?:Zero|Pos) )0x([0-9a-f]+)/g,(_,prefix,digits)=>{
   const word=BigInt("0x"+digits),level=Number(word%64n);
   if(level<3)throw Error("Insufficient reference fuel");
   min=Math.min(min,level);count++;
   return prefix+"0x"+(word-2n).toString(16);
 });
 if(count!==2060)throw Error("Incomplete set of bounded decisions");
 const name="closed_45_47_1_268435456_13_19_31_43_47",start=tail.indexOf("theorem "+name),end=tail.indexOf("\nend MathFleet.W114.Branch47Upper",start);
 if(start<0||end<0)throw Error("Missing exact parent closure");
 let target=tail.slice(start,end).replace("theorem "+name,"theorem optimal47").replace(/Derives 45 47/g,"Derives 43 47");
 target+=`
private theorem more : ∀ {n b c D : ℕ} {X : Finset ℕ}, Derives n b c D X → Derives (n+1) b c D X := by
  intro n
  induction n with
  | zero => intro b c D X h; exact False.elim h
  | succ n ih =>
    intro b c D X h
    rcases h with t | ⟨z,H,e,f,r,B,edge⟩
    · exact Or.inl t
    · refine Or.inr ⟨z,H,e,f,r,B,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hz hp hx
      exact ih (edge k j U hU hk hlo hz hp hx)

theorem ${name} : Derives 45 47 1 268435456 {13,19,31,43,47} :=
  more (more optimal47)
`;
 return {source:src.slice(0,split)+tail.slice(0,start)+target+tail.slice(end),count,min};
}
module.exports={withOptimalFuel};