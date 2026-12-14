function clipping(old,fresh){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const config=old.rows.map(r=>({tag:"prior",n:r.n,si:r.si,D:4*r.R2,fits:r.fits.filter(x=>x.q<=24).map(({p,q})=>({p,q}))})).concat(fresh.rows.map((r,si)=>({tag:"new",n:r.n,si,D:4*r.R2,fits:r.ps.map((p,j)=>({p,q:r.minWidths[j]}))})));
 let rows=[];
 for(let r of config){let b=r.fits.map(({p,q})=>({p,b:2*Math.min(q,p-q)-1}));if(!b.length)continue;let A=b.reduce((s,x)=>s+Math.log(x.p)/x.b,0),S=b.reduce((s,x)=>s+Math.log(x.p),0),D=r.D,ld=Math.log(D),oldDen=A-(.25+1/Math.min(...b.map(x=>x.b)))*ld;
  let choices=[{d:null,lambda:0,den:-ld/4,exact:D>1?-1:0,M:4},...[...new Set(b.map(x=>x.b))].map(d=>{let den=b.reduce((s,x)=>s+Math.log(x.p)/Math.max(d,x.b),0)-(.25+1/d)*ld;
   let M=b.reduce((m,x)=>lcm(m,Math.max(d,x.b)),lcm(4,d)),exact=null;if(Number.isSafeInteger(M)&&M<=200000){let L=b.reduce((s,x)=>s*BigInt(x.p)**BigInt(M/Math.max(d,x.b)),1n),R=BigInt(D)**BigInt(M/d+M/4);exact=L>R?1:L===R?0:-1;if(exact!==Math.sign(den)&&Math.abs(den)>1e-9)throw Error("sign disagreement")}return{d,lambda:1/d,den,exact,M:Number.isSafeInteger(M)?M:null}})];
  let best=choices.reduce((a,b)=>b.den>a.den?b:a);if(best.den+1e-10<oldDen)throw Error("clip domination");
  let removal=0,subset=[];if(b.length<=20){for(let mask=0;mask<2**b.length;mask++){let P=1,w=0,J=[];for(let i=0;i<b.length;i++)if(mask>>i&1){P*=b[i].p;if(P>D)break;w+=Math.log(b[i].p)/b[i].b;J.push(b[i].p)}if(P<=D&&w>removal){removal=w;subset=J}}}
  rows.push({...r,b,A,S,oldDen,clipped:best,allChoices:choices,knapsackDiagnostic:{removedMass:removal,subset,den:A-removal-ld/4}});
 }
 return {classification:"RESEARCH_ONLY",note:"All logarithmic denominators are diagnostics; exact signs checked where M≤200000 or lambda=0. Subset products exact, objective floating point. No geometric realization inferred from arithmetic mass.",rows,summary:{cases:rows.length,strictClip:rows.filter(r=>r.clipped.den>r.oldDen+1e-9).length,positiveClip:rows.filter(r=>r.clipped.den>0).length,positiveOld:rows.filter(r=>r.oldDen>0).length,positiveKnapsackDiagnostic:rows.filter(r=>r.knapsackDiagnostic.den>0).length,exactSignChecks:rows.reduce((s,r)=>s+r.allChoices.filter(x=>x.exact!==null).length,0),lambdaZeroBest:rows.filter(r=>r.clipped.lambda===0).length}};
}
const fs=require('fs');console.log(JSON.stringify(clipping(...process.argv.slice(2).map(x=>JSON.parse(fs.readFileSync(x,'utf8')))),null,2));
