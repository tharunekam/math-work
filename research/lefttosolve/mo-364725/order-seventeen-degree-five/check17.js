function check17(){
 const choose=(n,k)=>{const out=[];function rec(a,i){if(a.length===k){out.push(a);return}for(let j=i;j<n;j++)rec([...a,j],j+1)}rec([],0);return out};
 const inter=(a,b)=>a.filter(x=>b.includes(x));
 const triples=choose(6,3),ext=choose(4,2),ridges=choose(6,5);
 const exceptions=triples.flatMap(I=>ext.map(E=>({I,E,pairs:I.map(x=>I.filter(y=>x!==y))})));
 const cofaces=r=>r.pairs.map(P=>JSON.stringify([P,r.E]));
 const rows=r=>r.pairs.flatMap(P=>r.E.map(x=>JSON.stringify([P,x])));
 let pairs=0,distinctSix=0,common=0,packingCases=0,packingCharts=0,profiles=[];
 for(let i=0;i<exceptions.length;i++)for(let j=i+1;j<exceptions.length;j++){
  pairs++;let a=exceptions[i],b=exceptions[j],cs=inter(cofaces(a),cofaces(b)),rs=inter(rows(a),rows(b));
  if(cs.length>1)throw Error("coface uniqueness");
  if(cs.length){common++;continue}
  distinctSix++;
  if(![0,1,3].includes(rs.length))throw Error("row overlap");
  if(12-rs.length<=10){
   if(rs.length!==3||a.I.join()!==b.I.join()||inter(a.E,b.E).length!==1)throw Error("overlap classification");
   packingCases++;
   for(const S of ridges){if(S.filter(x=>!a.I.includes(x)).length<2)throw Error("omitted index packing");packingCharts++}
  }
 }
 for(let c=0;c<=12;c++)for(let e=20;e<=2*c;e++)for(let l=0;l<=12-c;l++)for(let t=0;t<=12-c-l;t++)for(let A=0;A<=6;A++){
   let h=12-c-l-t,B=6-A;
   if(e+2*A<=2*c+2*l&&B<=3*t)profiles.push({c,e,l,t,h,A,B,H:0})
 }
 if(profiles.length!==1||JSON.stringify(profiles[0])!==JSON.stringify({c:10,e:20,l:0,t:2,h:0,A:0,B:6,H:0}))throw Error("scalar profile");
 return {pairs,distinctSix,common,packingCases,packingCharts,profiles,status:"passed"};
}
console.log(JSON.stringify(check17()));
