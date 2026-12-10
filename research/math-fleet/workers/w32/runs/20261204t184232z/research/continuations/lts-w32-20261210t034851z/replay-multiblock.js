const fs=require('fs');
function replay(rows){
const norm=([x,y])=>x*x+y*y,plus=([x,y],[u,v])=>[x+u,y+v],times=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],str=x=>x.join(":"),half=([x,y])=>x>0n||x===0n&&y>0n,read=x=>x.map(BigInt),gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x},mod=(x,p)=>(x%p+p)%p,assert=(v,m)=>{if(!v)throw Error(m)};
let totals={mixed:0,pointChecks:0,edgePrimeChecks:0,fiberChecks:0,primeTests:0,vectorProfiles:0},summary=[],repaired=[];
for(let row of rows){
 const {b,k,r,blocks,types,ids}=row,ps=blocks.flat().map(BigInt),q=ps.reduce((x,y)=>x*y,1n);
 let gs=ps.map(p=>{for(let a=1n;a*a<p;a++)for(let c=1n;a*a+c*c<=p;c++)if(a*a+c*c===p)return [a,c];throw Error("split")});
 let roots=ps.map((p,i)=>{for(let d=2n;d*d<=p;d++)assert(p%d!==0n,"prime");totals.primeTests++;let [a,c]=gs[i];for(let t=0n;t<p;t++)if(mod(a+t*c,p)===0n)return t;throw Error("root")});
 const exact=(z,i)=>mod(z[0]+roots[i]*z[1],ps[i])===0n;
 const maxN=a=>a.reduce((m,z)=>norm(z)>m?norm(z):m,0n);
 const paletteGcd=a=>{let g=0n;for(let x of a)for(let y of a){g=gcd(g,norm(plus(x,y)));if(g===1n)return g}return g};
 function audit(a){let n=a.length;assert(new Set(a.map(str)).size===n&&a.every(half),"disjoint");for(let i=0;i<n;i++)for(let l=0;l<ps.length;l++){assert(exact(a[i],l)===!ids[i].includes(l),"type modular");totals.pointChecks++}
 let labels=new Map(),vec=new Set(),cp=new Set(),cl=new Set(),clean=0,g=0n,maxF=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let x=plus(a[i],a[j]),L=norm(x),u=new Set(ids[i].concat(ids[j]));assert(L>0n,"positive label");let U=ps.flatMap((p,l)=>L%p!==0n?[l]:[]),profile=ids[i].map((v,l)=>Math.min(v,ids[j][l])+","+Math.max(v,ids[j][l])).join("|");for(let l=0;l<ps.length;l++){assert(u.has(l)||exact(x,l),"coverage");assert(!U.includes(l)||u.has(l),"missing");totals.edgePrimeChecks++}
 if(!labels.has(L))labels.set(L,0);labels.set(L,labels.get(L)+1);vec.add(str(x));g=gcd(g,L);if(U.length===u.size){clean++;cp.add(profile);cl.add(L)}totals.mixed++
 }
 for(let [L,m] of labels){let slots=Array(b).fill(0);for(let l=0;l<ps.length;l++)if(L%ps[l]!==0n)slots[Math.floor(l/k)]++;let cap=slots.reduce((a,s)=>a*(s===0?k*k:s===1?2*k-1:2),1)*r*r;assert(m<=cap,"fiber cap");totals.fiberChecks++;maxF=Math.max(maxF,m)}
 assert(cl.size>=cp.size,"clean profiles");return {n,K:labels.size,V:vec.size,primitive:String(g),cleanProfiles:cp.size,cleanLabels:cl.size,cleanEdges:clean,maxF,maxNorm:String(maxN(a)),strictSubperiod:4n*maxN(a)<q,capRatio:Number(1000000n*maxN(a)/q)/1000000}
 }
 let a=row.A.map(read),c=row.control.map(read),oldA=audit(a),oldC=audit(c);assert(oldA.K===row.best.K&&oldC.K===row.base.K&&oldA.V===row.expected,"old counts");
 // Fix common parity for r=1 without abandoning type coverage: change one late component by (1+i).
 let reps=row.reps.map(read);
 if(r===1){let l=(b-1)*k;reps[l]=times(reps[l],[1n,1n]);if(!half(reps[l]))reps[l]=times(reps[l],[-1n,0n])}
 a=[];for(let t of types)for(let v=1;v<=r;v++){let z=[0n,0n];for(let j=0;j<b;j++)z=plus(z,times(reps[t[j]],[BigInt(j===0?v:1),0n]));a.push(z)}
 let cap=maxN(a),w=a.findIndex(z=>norm(z)===cap),pools=[],control=[];
 for(let t of types){let h=[1n,0n];for(let l=0;l<ps.length;l++)if(!t.includes(l))h=times(h,gs[l]);let pool=[];for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++){let z=times(h,[BigInt(x),BigInt(y)]);if(half(z)&&norm(z)<=cap&&t.every(l=>!exact(z,l)))pool.push(z)}pool.sort((x,y)=>norm(x)<norm(y)?-1:norm(x)>norm(y)?1:str(x).localeCompare(str(y)));assert(pool.length>r,"pool");pools.push(pool);control.push(...pool.slice(0,r))}
 control[w]=a[w];let repairs=0;if(paletteGcd(control)!==1n){outer:for(let i=0;i<control.length;i++){if(i===w)continue;let old=control[i];for(let z of pools[Math.floor(i/r)].slice(r,30)){if(control.some(t=>str(t)===str(z)))continue;control[i]=z;if(paletteGcd(control)===1n){repairs++;break outer}}control[i]=old}}
 const aa=audit(a),cc=audit(control);assert(aa.K===aa.V&&aa.V===row.expected,"new vector/label count");assert(aa.maxNorm===cc.maxNorm,"equal radius");assert(aa.primitive==="1"&&cc.primitive==="1","primitive repair");
 totals.vectorProfiles+=aa.V;
 summary.push({b,k,r,oldA,oldC,newA:aa,newC:cc,repairs});
 repaired.push({b,k,r,blocks,ids,types,reps:reps.map(x=>x.map(String)),A:a.map(x=>x.map(String)),control:control.map(x=>x.map(String)),witness:w,constructed:aa,baseline:cc})
}
return {totals,summary,repaired}
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
