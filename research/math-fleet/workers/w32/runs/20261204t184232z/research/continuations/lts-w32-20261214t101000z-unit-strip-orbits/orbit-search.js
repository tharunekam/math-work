function study(){
 const mod=(x,p)=>(x%p+p)%p,N=(a,b=[0,0])=>{let x=a[0]-b[0],y=a[1]-b[1];return x*x-x*y+y*y;},rot=([x,y])=>[x-y,x],orbit=a=>{let v=a,ans=[];for(let i=0;i<6;i++){ans.push(v);v=rot(v)}return ans},key=a=>a.join(','),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1],gcd=(a,b)=>b?gcd(b,a%b):a;
 let s=772149;const rand=()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296},ri=n=>Math.floor(rand()*n),shuf=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){let j=ri(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
 let rows=[];
 const scopes=[{ps:[19,31,61,127],R:30},{ps:[13,37,109,337],R:32},{ps:[31,73,139,277],R:35},{ps:[19,61,193,397,769],R:45}];
 for(let si=0;si<scopes.length;si++){
  const {ps,R}=scopes[si],P=ps.reduce((a,b)=>a*b,1);
  const locals=ps.map(p=>{let roots=Array.from({length:p},(_,x)=>x).filter(x=>mod(x*x+x+1,p)===0);if(roots.length!==2)throw Error("split");let u=mod(1+roots[0],p),tags=new Array(p).fill(-1),groups=[];for(let x=1;x<p;x++)if(tags[x]<0){let g=[],z=x;do{tags[z]=groups.length;g.push(z);z=mod(z*u,p)}while(z!==x);if(g.length!==6)throw Error("unit order");groups.push(g)}return {p,roots,tags,groups,q:Math.round(groups.length/2)}});
  let ambient=[];let h=Math.ceil(2*R/Math.sqrt(3));for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if((x||y)&&N([x,y])<=R*R){let a=[x,y],o=orbit(a);if(cmp(a,o.slice().sort(cmp)[0])===0)ambient.push({a,o,L:N(a),tags:locals.map(l=>l.roots.map(r=>l.tags[mod(x+r*y,l.p)]))})}
  ambient.sort((a,b)=>a.L-b.L||cmp(a.a,b.a));
  let best=null;
  for(let t=0;t<240;t++){
    let sets=locals.map(l=>[new Set(shuf(l.groups.map((_,i)=>i)).slice(0,l.q)),new Set(shuf(l.groups.map((_,i)=>i)).slice(0,l.q))]);
    let eligible=ambient.filter(a=>a.tags.every(([u,v],i)=>sets[i][0].has(u)!==sets[i][1].has(v)));
    // Prefer many nearby points, tie-break by total count.
    let score=eligible.reduce((z,a)=>z+R*R+1-a.L,0);
    if(!best||score>best.score)best={sets,eligible,score};
  }
  let E=best.eligible;
  for(let k of [6,12,18]){
    if(E.length<2*k)continue;
    // Use fixed physical radius: up to max of 2k nearest orbits, plus 25% in squared radius.
    let lim=Math.min(R*R,Math.ceil(E[2*k-1].L*1.25)),pool=E.filter(a=>a.L<=lim),M=pool.length;
    let table=Array.from({length:M},(_,i)=>Array.from({length:M},(_,j)=>[...new Set(pool[j].o.map(b=>N(pool[i].a,b)))]));
    function evaluate(a,b){let counts=new Map;for(let i of a)for(let j of b)for(let L of table[i][j])counts.set(L,(counts.get(L)||0)+1);return counts}
    function full(a,b){return new Set(a.flatMap(x=>b.map(y=>N(x,y))))}
    function admissible(a,b){let ls=evaluate(a,b);return [...ls.keys()].reduce(gcd,0)===1&&ps.every(p=>[...ls.keys()].some(L=>L%p===0))}
    let init=null;for(let t=0;t<100;t++){let sel=shuf(Array.from({length:2*k},(_,i)=>i)),a=sel.slice(0,k),b=sel.slice(k),K=evaluate(a,b).size;if(admissible(a,b)&&(!init||K<init.K))init={a,b,K}}
    if(!init)continue;
    let a=init.a.slice(),b=init.b.slice(),K=init.K;
    let accepted=0;for(let t=0;t<4500;t++){let aa=a.slice(),bb=b.slice(),j=ri(k),l=ri(k);
      if(rand()<0.48){[aa[j],bb[l]]=[bb[l],aa[j]]}else{let u=ri(M);if(aa.includes(u)||bb.includes(u))continue;if(rand()<0.5)aa[j]=u;else bb[l]=u}
      let kk=evaluate(aa,bb).size;if(kk<K&&admissible(aa,bb)){a=aa;b=bb;K=kk;accepted++}
    }
    let A=a.flatMap(i=>pool[i].o),B=b.flatMap(i=>pool[i].o),D=full(A,B);if(D.size!==K||D.has(0))throw Error("orbit palette");
    let all=pool.flatMap(a=>a.o),control=Infinity;
    for(let t=0;t<30;t++){let f=shuf(all),x=f.slice(0,6*k),y=f.slice(6*k,12*k),c=full(x,y);if([...c].reduce(gcd,0)===1&&ps.every(p=>[...c].some(L=>L%p===0)))control=Math.min(control,c.size)}
    let pairs={three:0,four:0,six:0};for(let i of a)for(let j of b){let z=table[i][j].length;if(z===3)pairs.three++;else if(z===4)pairs.four++;else if(z===6)pairs.six++;else throw Error("bad orbit cardinality "+z)}
    let actualR2=Math.max(...A.concat(B).map(x=>N(x)));rows.push({si,ps,P,n:6*k,lim,actualR2,poolOrbits:M,eligibleOrbits:E.length,qs:locals.map(l=>6*l.q),roots:locals.map(l=>l.roots),sets:best.sets.map(([s,t],i)=>[... [s,t].map(u=>[...u].flatMap(j=>locals[i].groups[j]).sort((a,b)=>a-b))]),initialK:init.K,K,randomControl:Number.isFinite(control)?control:null,accepted,pairs,A,B,initialA:init.a.flatMap(i=>pool[i].o),initialB:init.b.flatMap(i=>pool[i].o),palette:[...D].sort((a,b)=>a-b)})
  }
 }
 return {kind:"RESEARCH_ONLY",seed:772149,rows};
}
console.log(JSON.stringify(study(),null,2));
