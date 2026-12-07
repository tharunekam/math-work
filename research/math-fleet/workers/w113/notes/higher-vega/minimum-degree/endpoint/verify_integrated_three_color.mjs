function replay(){
 const groups=[['cd','da','db','de','df'],['ab','ca','cb'],['ef','ce','cf']];
 const meet=(x,y)=>Array.from(x).some(v=>y.includes(v));
 const check=(p,t)=>{if(!p)throw Error(t);};
 let pairs=0,proper=0;
 for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(const x of groups[i])for(const y of groups[j]){
  if(i===j&&x>=y)continue;
  if(!meet(x,y)){check(i!==j,'color conflict');proper++;}
  pairs++;
 }
 check(pairs===55,'eleven labels');
 const pow=n=>10n**BigInt(n);
 // D^(1/3)<=2/21 for D<=1e-4, hence 13/3+7D^(1/3)<=5.
 check(21n**3n<=8n*pow(4),'cubic coefficient');
 // At D+2epsilon<=1e-132, 2epsilon<=1e-132 and D^(1/3)<=1e-44.
 check(1n+10n*pow(88)<2n*pow(90),'absolute cyclic edit');
 check(1n+10n*pow(88)<pow(90),'absolute completed deficit');
 check(13n<pow(2),'four cycle degree loss');
 let tripleCases=0;
 for(let p=0;p<8;p++){
  const edges=[p&1,(p>>1)&1,(p>>2)&1];
  if(edges.every(x=>x===1))continue;
  const odd=edges.reduce((a,b)=>a^b,0);
  check(!odd||edges.reduce((a,b)=>a+b,0)===1,'odd transversal');
  tripleCases++;
 }
 return {status:'verified',normal_types:11,normal_dyads:pairs,
   permissible_disjoint_dyads:proper,proper_colors:groups,
   triangle_free_transversal_patterns:tripleCases,
   integrated_cutoff:'1e-132',marked_pointwise_cutoff:'1e-134'};
}
console.log(JSON.stringify(replay(),null,2));
