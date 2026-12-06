function check(){
 const choose=(a,k)=>k===0?[[]]:a.flatMap((x,i)=>choose(a.slice(i+1),k-1).map(s=>[x,...s]));
 const triples=choose([0,1,2,3,4,5],3),ext=choose([0,1,2,3],2);
 const set=a=>new Set(a), union=(a,b)=>set([...a,...b]), meet=(a,b)=>set([...a].filter(x=>b.has(x)));
 const cf=(I,E)=>set(choose(I,2).map(P=>`${P.join(",")}|${E.join(",")}`));
 const ridges=C=>set([...C].flatMap(c=>{const [P,E]=c.split("|");return E.split(",").map(x=>`${P}|${x}`)}));
 const indices=R=>set([...R].flatMap(r=>r.split("|")[0].split(",")));
 const assert=(b)=>{if(!b)throw Error("failed invariant")};
 const rows=triples.flatMap(I=>ext.map(E=>({I,E,C:cf(I,E)})));
 let disjoint=0,small=0,shared=0,trip=0,tight=0;
 for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  const A=rows[i],B=rows[j],U=union(A.C,B.C),S=meet(A.C,B.C);
  assert(S.size<=1);
  if(S.size===0){
   disjoint++;const R=ridges(U);
   assert(R.size>=9);
   if(R.size<=9){small++;assert(indices(R).size===3);}
  }else{
   shared++;const V=set([...U].filter(x=>!S.has(x))),R=ridges(V),W=ridges(S);
   assert(R.size===8&&meet(R,W).size===0);
   for(const w of W){
    const Q=union(R,set([w])),endpoints=set([...Q].flatMap(c=>{const [P,x]=c.split("|");return P.split(",").map(p=>`${p}|${x}`)}));
    assert(endpoints.size===8);
   }
  }
 }
 for(let i=0;i<triples.length;i++)for(let j=i+1;j<triples.length;j++)for(let k=j+1;k<triples.length;k++){
  trip++;const C=[triples[i],triples[j],triples[k]].map(I=>cf(I,[0,1]));
  const U=union(union(C[0],C[1]),C[2]);assert(U.size>=6);
  if(U.size===6){tight++;let need=0;for(const c of U){let m=C.filter(S=>S.has(c)).length;need+=3-m;}assert(need===9);assert(ridges(U).size===12);}
 }
 return {pairs:rows.length*(rows.length-1)/2,disjoint,small,shared,triples:trip,tight,exceptions:0};
}
console.log(JSON.stringify(check()));
