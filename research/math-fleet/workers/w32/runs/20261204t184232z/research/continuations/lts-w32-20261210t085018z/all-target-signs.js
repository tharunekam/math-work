function signedAll() {
 const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,mod=(a,p)=>(a%p+p)%p,gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const prod=xs=>xs.reduce(mul,[1n,0n]),conj=([x,y])=>[x,-y],check=(b,m)=>{if(!b)throw Error(m)};
 function prime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true}
 function block(start,k){let a=[];for(let p=start;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a}
 function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("split")}
 function inv(a,p){a=mod(a,p);let r=1n;while(a*r%p!==1n)r++;return r}
 function near(a,b){return a>=0n?(a+b/2n)/b:-((-a+b/2n)/b)}
 let seed=0xc971a39f;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function run(spec,buffer){
   let blocks=spec.map(([p,k])=>block(p,k));blocks.push(block(buffer[0],buffer[1]));let b=blocks.length,ps=blocks.flat(),gs=ps.map(gp),slots=blocks.flatMap((r,j)=>r.map((p,k)=>({p,j,k}))),T=slots.filter(s=>s.j<b-1),q=ps.reduce((a,p)=>a*BigInt(p),1n),H=prod(T.map(s=>conj(gp(s.p)))),Q=norm(H);
   let G=prod(gs),hs=gs.map((_,i)=>prod(gs.filter((_,j)=>i!==j)));
   function scalarCRT(i){let r=0n,m=1n;for(let s of T){let p=BigInt(s.p),[u,v]=gp(s.p),root=mod(v*inv(u,p),p),[a,c]=gs[i],val=mod(a+c*inv(root,p),p); // opposite root for i is -root, so evaluate x + root*y? root^2=-1; eval x+root*y= x+root*y; chosen pi a+ib zero at i=root (a+b*root = a+b^2/a=0). opposite eval i=-root.
       val=mod(a-root*c,p);
       let desired=slots[i].j===s.j?(slots[i].k===s.k?val:-val):0n;
       let t=mod((desired-r)*inv(m,p),p);r+=m*t;m*=p;
     }check(m===Q,"CRT norm");return r}
   let pools=slots.map((s,i)=>{let r=scalarCRT(i),u=near(r*H[0],Q),v=near(-r*H[1],Q),z=add([r,0n],mul(H,[-u,-v])),p=BigInt(s.p),[a,c]=gs[i],root=mod(c*inv(a,p),p),out=[];
     for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++){let w=add(z,mul(H,[BigInt(x),BigInt(y)]));if(mod(w[0]+root*w[1],p)!==0n)out.push(w)}
     out.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:0);check(out.length>0,"nonempty");return out;
   });
   function build(cs){let A=[{z:[0n,0n],t:[]}],off=0;for(const block of blocks){let h=hs.slice(off,off+block.length).map((z,i)=>mul(z,cs[off+i]));off+=block.length;A=A.flatMap(a=>h.map((z,j)=>({z:add(a.z,z),t:[...a.t,j]})))}return A}
   function inspect(A){let X=0n,g=0n;for(let a of A)if(norm(a.z)>X)X=norm(a.z);for(let i=0;i<A.length&&g!==1n;i++)for(let j=i;j<A.length&&g!==1n;j++)g=gcd(g,norm(add(A[i].z,A[j].z)));return {X,g}}
   let best=null;for(let t=0;t<80;t++){let cs=pools.map(p=>p[t===0?0:rand(Math.min(4,p.length))]),A=build(cs),v=inspect(A);if(v.g===1n&&(!best||v.X<best.X))best={cs,A,...v}}
   check(best!==null,"primitive choice");let A=best.A,n=A.length,K=new Set(),P=new Set(),finger=new Set(),g=0n,erased=0,eligible=0;let profileToLabel=new Map(),labelToProfiles=new Map(),pinMin=n,pinMax=0;
   for(let i=0;i<n;i++){let pin=new Set();for(let j=0;j<n;j++){let z=add(A[i].z,A[j].z),L=norm(z),l=L.toString(),p=A[i].t.map((x,k)=>[Math.min(x,A[j].t[k]),Math.max(x,A[j].t[k])].join(":")).join("|");check(L>0n,"positive");K.add(l);P.add(p);pin.add(l);g=gcd(g,L);
     let f=[];for(let s of T){let p=BigInt(s.p),expected=A[i].t[s.j]===s.k&&A[j].t[s.j]===s.k;check((L%p!==0n)===expected,"exact targeted fingerprint");if(expected)f.push(s.p);if(A[i].t[s.j]!==A[j].t[s.j]&&(A[i].t[s.j]===s.k||A[j].t[s.j]===s.k)){eligible++;if(L%p===0n)erased++}}
     finger.add(f.join(","));if(profileToLabel.has(p))check(profileToLabel.get(p)===l,"additive profile");else profileToLabel.set(p,l);
     if(!labelToProfiles.has(l))labelToProfiles.set(l,new Set());labelToProfiles.get(l).add(p);
   }pinMin=Math.min(pinMin,pin.size);pinMax=Math.max(pinMax,pin.size)}
   check(g===1n&&best.X<q*q,"primitive radius");check(new Set([...A.map(a=>a.z.join()),...A.map(a=>a.z.map(x=>-x).join())]).size===2*n,"balanced disjoint");
   return {blocks,n,q:q.toString(),Q:Q.toString(),X:best.X.toString(),radiusOverPeriod:Math.sqrt(Number(best.X)/Number(q*q)),targetMass:T.reduce((a,s)=>a+Math.log(s.p)/s.p,0),K:K.size,profiles:P.size,targetFingerprints:finger.size,erased,eligible,pinMin,pinMax,maxProfilesPerLabel:Math.max(...[...labelToProfiles.values()].map(s=>s.size)),coefficients:best.cs.map(z=>z.map(String)),points:A.map(a=>({t:a.t,z:a.z.map(String)}))};
 }
 return [run([[5,3],[101,3]],[1009,4]),run([[5,4],[101,4]],[10009,4]),run([[5,4],[101,4],[1009,4]],[10009,4]),run([[5,5],[101,5],[1009,5]],[10009,4])]
}
console.log(JSON.stringify(signedAll(),null,2));
