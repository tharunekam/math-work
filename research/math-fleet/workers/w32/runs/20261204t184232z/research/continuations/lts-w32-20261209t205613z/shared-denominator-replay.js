// node shared-denominator-replay.js external-shared-search.json
function replay(data){
 const B=BigInt, N=([x,y])=>x*x+y*y, det=([x,y],[u,v])=>x*v-y*u, sub=([x,y],[u,v])=>[x-u,y-v], dot=([x,y],[u,v])=>x*u+y*v, abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x;}, mod=(a,m)=>(a%m+m)%m, orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]], assert=(x,m)=>{if(!x)throw Error(m);};
 function factor(q){let f=[];for(let p=3n;p*p<=q;p+=2n)if(q%p===0n){let e=0;while(q%p===0n){q/=p;e++;}f.push([p,e]);}if(q>1n)f.push([q,1]);return f;}
 function inv(a,m){let x=0n,y=1n,r=m,s=mod(a,m);while(s){let k=r/s;[r,s]=[s,r-k*s];[x,y]=[y,x-k*y];}assert(r===1n,"inverse");return mod(x,m);}
 function ideal(d){let q=N(d)/gcd(N(d),2n);return new Map(factor(q).map(([p,e])=>{let root=mod(d[1]*inv(d[0],p),p);return [String(p)+":"+String(root),{p,e}];}));}
 function combined(ds,op){let maps=ds.map(ideal),keys=new Set(maps.flatMap(m=>[...m.keys()]));let v=1n;for(let k of keys){let a=maps.map(m=>m.get(k)?.e||0),p=maps.find(m=>m.has(k)).get(k).p;v*=p**BigInt(op(...a));}return v;}
 const ps=data.ps.map(B),gs=data.gs.map(z=>z.map(B)),g=data.g.map(B),radcap=B(data.R),crt=B(data.Q);
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
 function config(A){let clouds=A.map(c=>c.flatMap((t,i)=>t.flatMap(a=>orb(a.z.map(B)).map(z=>({z,t:i,E:a.E}))))),n=clouds[0].length,all=clouds.flat(),rad=0n,gg=0n,labels=[],pair=[],checks=0;assert(n===clouds[1].length&&new Set(all.map(a=>a.z.join(","))).size===2*n,"balanced disjoint");for(let c=0;c<2;c++)for(let a of clouds[c]){let v=N(a.z);if(v>rad)rad=v;assert(v>0n&&v<=radcap&&mod(a.z[0]+a.z[1],2n)===B(c),"radius parity");for(let i=0;i<ps.length;i++)assert(div(a.z,i,false)===full(c,a.t,i)&&div(a.z,i,true)===a.E.includes(i),"orientation");}
 for(let a of clouds[0])for(let b of clouds[1]){let k=N(sub(a.z,b.z));assert(k%ps[2*(a.t>>1)+(b.t>>1)]===0n&&k%ps[4+2*(a.t&1)+(b.t&1)]===0n,"mixed coverage");labels.push(k);if(a.t===0&&b.t===0)pair.push(k);gg=gcd(gg,k);checks++;}
 let uniq=a=>{a.sort((x,y)=>x<y?-1:x>y?1:0);return a.reduce((n,v,i)=>n+(i===0||v!==a[i-1]?1:0),0);};assert(gg===1n&&4n*rad<crt,"primitive subperiod");return {n,K:uniq(labels),pairK:uniq(pair),rad,checks};}
 let base=config(data.baseline),results=[],mixed=base.checks,localChecks=0,anchorChecks=0;
 for(let z of data.results){let ds=z.ds.map(a=>a.map(B)),qs=ds.map(d=>N(d)/gcd(N(d),2n)),L=B(z.c?data.P:data.L),P=B(z.c?data.L:data.P),hs=[[0,1],[0,2],[1,2]].map(([i,j])=>combined([ds[i],ds[j]],Math.min)),Q=combined(ds,Math.max),triple=combined(ds,Math.min),prod=qs.reduce((a,b)=>a*b,1n);assert(Q*hs.reduce((a,b)=>a*b,1n)===prod*triple,"index identity");assert(8n*Q>=L**3n*triple,"spacing bound");let starts=[0,0,1],anchors=[],pts=z.pins.map(a=>a.map(B));for(let i=0;i<3;i++){let j=(i+1)%3;assert(det(ds[i],ds[j])%(L*hs[[[0,1],[0,2],[1,2]].findIndex(a=>a.includes(i)&&a.includes(j))])===0n,"strengthened determinant");}
 function quotient(w,s){let a=mul(w,[g[0],-g[1]]),d=N(g)*s;assert(a.every(x=>x%d===0n),"quotient");return a.map(x=>x/d);}
 for(let group of z.witness){let Z=group.map(a=>a.map(B)),v=quotient(Z[0],L);anchors.push(v);for(let i=0;i<3;i++){let a=quotient(pts[starts[i]],1n),x=sub(a,v.map(w=>w*L));assert(gcd(gcd(x[0],x[1]),L)===1n,"primitive offset");assert(det(ds[i],x)%(L*qs[i])===0n,"actual offset denominator");assert(N(sub(pts[starts[i]],Z[0]))===N(sub(pts[starts[i]],Z[i+1])),"reflection label");localChecks++;}for(let i=0;i<3;i++){let sides=i===0?[1,2]:i===1?[1,3]:[2,3];assert(sides.every(j=>N(sub(pts[i],Z[0]))===N(sub(pts[i],Z[j]))),"triple labels");}}
 for(let i=0;i<anchors.length;i++)for(let j=i+1;j<anchors.length;j++){assert(N(sub(anchors[i],anchors[j]))%Q===0n,"anchor norm");anchorChecks++;}
 let s=config(z.A);assert(s.K===z.stats.K&&s.pairK===z.stats.pairK,"actual palette mismatch");mixed+=s.checks;results.push({c:z.c,qs,Q,scalarLCM:z.Q,hs,triple,witnesses:z.witness.length,...s});}
 // Exhaustively check direction pairs at small norms, including compatible and opposite roots.
 let dirs=[];for(let x=1n;x<=14n;x++)for(let y=-14n;y<=14n;y++)if(gcd(x,y)===1n)dirs.push([x,y]);
 let pairChecks=0,same=0,opposite=0,primitiveOffsetChecks=0;
 for(let i=0;i<dirs.length;i++)for(let j=i+1;j<dirs.length;j++){let a=dirs[i],b=dirs[j],D=det(a,b);if(!D)continue;let h=combined([a,b],Math.min),Q=combined([a,b],Math.max),qa=N(a)/gcd(N(a),2n),qb=N(b)/gcd(N(b),2n);assert(D%h===0n&&Q*h===qa*qb,"common orientation");pairChecks++;if(h>1n)same++;if(gcd(qa,qb)>h)opposite++;
 for(let L of [5n,13n,17n,65n]){if(D%L)continue;for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++){if(gcd(gcd(x,y),L)!==1n||det(a,[x,y])%(L*qa)||det(b,[x,y])%(L*qb))continue;assert(D%(L*h)===0n,"primitive strengthened modulus");primitiveOffsetChecks++;}}}
 return {base,results,mixed,localChecks,anchorChecks,pairChecks,same,opposite,primitiveOffsetChecks};
}

console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),(_,x)=>typeof x==='bigint'?x.toString():x,2));
