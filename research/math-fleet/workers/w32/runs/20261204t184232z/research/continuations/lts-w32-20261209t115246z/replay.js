function replay(results){
 const norm=([x,y])=>x*x+y*y, dot=([x,y],[u,v])=>x*u+y*v, d=(a,b)=>norm(a)+norm(b)-2n*dot(a,b), mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a}, orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]], key=z=>z.join(",");
 let pairs=0,local=0,orbitPairs=0,overlapHistogram=[0,0,0,0,0],sameRadiusMatches=0,withinOrbitDeficit=0;
 const details=[];
 for(const r of results)for(const [which,expected] of [["initial",r.baseline],["A",r.final]]){
 const ps=r.ps.map(BigInt),gs=r.gs.map(z=>z.map(BigInt)),q=ps.reduce((a,b)=>a*b,1n),reps=r[which].map(c=>c.flat().map(z=>z.map(BigInt))),sets=reps.map(c=>c.flatMap(orb));
 const n=r.n;if(sets.some(c=>c.length!==n)||new Set(sets.flat().map(key)).size!==2*n)throw Error("size");
 let maxN=0n, g=0n,K=new Map(),pins=sets.map(c=>c.map(()=>new Set())), hist=[0,0,0,0,0], radial=0,internal=0;
 for(let c=0;c<2;c++)for(let j=0;j<n;j++){
 const z=sets[c][j],t=Math.floor(j/(n/4));if((z[0]+z[1]-BigInt(c))%2n)throw Error("parity");if(norm(z)>maxN)maxN=norm(z);
 for(let i=0;i<8;i++){const u=mul(z,[gs[i][0],-gs[i][1]]),actual=u.every(v=>v%ps[i]===0n),row=i<4?i:i-4,type=i<4?t>>1:t&1;const want=c===0?(row>>1)===type:(row&1)===type;if(actual!==want)throw Error("type");local++}
 }
 if(maxN>BigInt(r.cap)||4n*maxN>=q)throw Error("radius");
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const v=d(sets[0][i],sets[1][j]),s=Math.floor(i/(n/4)),t=Math.floor(j/(n/4));
 if(v<=0n||v%ps[2*(s>>1)+(t>>1)]||v%ps[4+2*(s&1)+(t&1)])throw Error("coverage");
 g=gcd(g,v);K.set(v,(K.get(v)||0)+1);pins[0][i].add(v);pins[1][j].add(v);pairs++;
 }
 const pc=pins.flat().map(s=>s.size),actual={K:K.size,gcd:Number(g),maxN:Number(maxN),shared:n*n,pinnedDeficit:2*n*n-pc.reduce((a,b)=>a+b,0),minPin:Math.min(...pc),maxPin:Math.max(...pc),maxFiber:Math.max(...K.values())};
 if(Object.keys(actual).some(k=>actual[k]!==expected[k]))throw Error("metrics mismatch");
 for(let c=0;c<2;c++)for(const a of reps[c]){
 const B=reps[1-c],labels=B.map(b=>new Set(orb(b).map(z=>d(a,z))));
 for(const s of labels)internal+=4-s.size;
 for(let i=0;i<B.length;i++)for(let j=0;j<i;j++){
 const k=[...labels[i]].filter(v=>labels[j].has(v)).length;hist[k]++;orbitPairs++;
 const same=norm(B[i])===norm(B[j]);
 if(same&&k){if(k!==4||labels[i].size!==4||labels[j].size!==4)throw Error("equal-radius classification");radial++}
 if(!same&&k===4)throw Error("unequal-radius classification");
 }
 }
 hist.forEach((x,i)=>overlapHistogram[i]+=x);sameRadiusMatches+=radial;withinOrbitDeficit+=internal;
 details.push({n,p:r.ps[4],mode:r.mode,which,actual,overlaps:hist,equalRadiusMatches:radial,withinOrbitDeficit:internal});
 }
 // Enumerate all rational intersection pins of nonparallel equality lines.
 // Small integer orbits, exact BigInt rational coordinates; no floating point geometry.
 const bs=[];for(let x=1;x<=6;x++)for(let y=0;y<=6;y++)bs.push([BigInt(x),BigInt(y)]);
 let unequal=0,equal=0,ratio2=0,intersections=0,triplePins=0,doublePins=0,maxTriple=0,maxGenericTriple=0,maxGenericDouble=0,repeatDiffCases=0,maxEqualLines=0;
 for(let i=0;i<bs.length;i++)for(let j=0;j<i;j++){
 const b=bs[i],c=bs[j],B=norm(b),C=norm(c),lines=[];
 for(const u of orb(b))for(const v of orb(c))lines.push([u[0]-v[0],u[1]-v[1]]);
 if(B===C){equal++;const dirs=new Set(lines.map(([x,y])=>{const g=gcd(x,y);x/=g;y/=g;if(x<0n||x===0n&&y<0n){x=-x;y=-y}return key([x,y])}));if(dirs.size>4)throw Error("equal radial lines");maxEqualLines=Math.max(maxEqualLines,dirs.size);continue}
 unequal++;const exceptional=B===2n*C||C===2n*B;if(exceptional)ratio2++;
 const counts=new Map();for(const v of lines)counts.set(key(v),(counts.get(key(v))||0)+1);
 if([...counts.values()].some(v=>v>2))throw Error("triple same difference");
 if(counts.size<16){repeatDiffCases++;if(!exceptional)throw Error("ratio classification")}
 const seen=new Map();let dp=0,tp=0;
 for(let k=0;k<16;k++)for(let l=0;l<k;l++){
 const [x,y]=lines[k],[u,v]=lines[l],det=x*v-y*u;if(!det)continue;
 let den=2n*det,X=(B-C)*(v-y),Y=(B-C)*(x-u);
 const g=gcd(gcd(X,Y),den);X/=g;Y/=g;den/=g;if(den<0n){X=-X;Y=-Y;den=-den}
 const id=key([X,Y,den]);if(seen.has(id))continue;
 const label=z=>den*norm(z)-2n*(X*z[0]+Y*z[1]);const L=new Set(orb(b).map(label)),M=new Set(orb(c).map(label));
 const k2=[...L].filter(v=>M.has(v)).length;if(k2===4)throw Error("four unequal");seen.set(id,k2);intersections++;
 if(k2>=2)dp++;if(k2>=3)tp++;
 }
 if(tp>(exceptional?56:36)||!exceptional&&dp>112)throw Error("pin bound");
 doublePins+=dp;triplePins+=tp;maxTriple=Math.max(maxTriple,tp);if(!exceptional){maxGenericTriple=Math.max(maxGenericTriple,tp);maxGenericDouble=Math.max(maxGenericDouble,dp)}
 }
 return {cases:details.length,pairs,local,orbitPairs,overlapHistogram,sameRadiusMatches,withinOrbitDeficit,synthetic:{unequal,equal,ratio2,intersections,triplePins,doublePins,maxTriple,maxGenericTriple,maxGenericDouble,repeatDiffCases,maxEqualLines},details};
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2]||'grouped-orbits.json','utf8'))),null,2));
