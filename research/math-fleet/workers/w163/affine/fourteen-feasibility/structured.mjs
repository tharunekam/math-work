function structured(){
 let tests=0,positive=0,excluded=0,rigidity=0;
 const range=n=>Array.from({length:n},(_,i)=>i);
 for(let f=2;f<=5;f++)for(let d=0;d<2;d++)for(let t=0;t<30;t++){
  let u=1,v=2,N=64;
  let cosets=range(16).map(x=>4*x);
  // deterministic cyclic choice of distinct cosets
  let c=range(f+2).map(x=>cosets[(t+x*3)%16]);
  let A=c.slice(0,f).flatMap(x=>[x,x+1,x+2,x+3]);
  A.push(c[f],d?c[f]^3:c[f+1]);
  let S=new Set(A);
  function info(w){let un=A.filter(x=>!S.has(x^w)).sort((a,b)=>a-b),rep=A.filter(x=>x<(x^w)&&S.has(x^w));let s=rep.reduce((a,b)=>a^b,0);return {un,dep:rep.length%2===0&&(s===0||s===w)};}
  let a=info(u),b=info(v);tests++;
  if(a.un.length!==2||b.un.length!==2)throw Error("bad construction");
  if(f%2===0){positive++;if(!a.dep||!b.dep)throw Error("even full count");}
  else{excluded++;if(a.dep||b.dep)throw Error("odd full count");}
  if(a.dep){for(let w=1;w<N;w++){let z=info(w);if(w!==u&&z.un.length===2){rigidity++;if(a.un.join()!==z.un.join())throw Error("bad rigidity");}}}
 }
 return {tests,positive,excluded,rigidity};
}
console.log(JSON.stringify(structured(),null,2));
