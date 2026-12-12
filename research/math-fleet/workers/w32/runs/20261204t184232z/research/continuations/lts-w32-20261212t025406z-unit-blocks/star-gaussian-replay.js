function replay(stars){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return abs(a)},mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b;
 const assert=(b,s)=>{if(!b)throw Error(s)};
 function factors(n){let out=[];for(let p=2n;p*p<=n;p++)if(n%p===0n){out.push(p);n/=p;assert(n%p!==0n,"not squarefree")}if(n>1n)out.push(n);return out}
 function split(p){for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return[a,b];throw Error("not split")}
 function den([x,y,q]){let d=[1n,0n];for(let p of factors(q)){let pi=split(p),v=mul([x,y],conj(pi));if(v[0]%p!==0n||v[1]%p!==0n)pi=conj(pi);let v2=mul([x,y],conj(pi));assert(v2.every(z=>z%p===0n),"orientation");d=mul(d,conj(pi))}return d}
 function setup(s){let [a,b]=s.a.map(BigInt);return [[a*a-b*b,2n*a*b,BigInt(s.r)],...s.pairs.flat().map(v=>v.map(BigInt))]}
 function count(rows,r,M,control=false){
 let Q=rows.reduce((p,z)=>p*z[2],1n);assert(rows.every(([x,y,q])=>x*x+y*y===q*q),"unit");
 let C=rows.reduce((p,z)=>mul(p,den(z)),[1n,0n]);assert(norm(C)===Q,"scale");
 let w=rows.map(([x,y,q])=>{let t=mul(C,[x,y]);assert(t.every(v=>v%q===0n),"integral");let z=t.map(v=>v/q);assert(norm(z)===Q,"row norm");return z});
 let g=w.length,A=[],B=[],seen=new Set();for(let mask=0;mask<2**g;mask++){let x=0n,y=0n,parity=0;for(let i=0;i<g;i++)if(mask>>i&1){x+=w[i][0];y+=w[i][1];parity^=1}let key=x+","+y;assert(!seen.has(key),"duplicate");seen.add(key);(parity?B:A).push({mask,x,y})}
 let D=new Set(),pins=new Map([...A,...B].map(p=>[p.mask,new Map()])),G=0n,selected=Q*BigInt(M)/BigInt(r),selectedEdges=0,unitEdges=0;
 for(let a of A)for(let b of B){let d=norm([a.x-b.x,a.y-b.y]);assert(d>0n,"disjoint");G=gcd(G,d);D.add(d);for(let p of [a,b]){let m=pins.get(p.mask);m.set(d,(m.get(d)||0)+1)}if(d===selected)selectedEdges++;if(d===Q)unitEdges++}
 let minPin=Math.min(...[...pins.values()].map(m=>m.size)),nonunitPins=[...pins.values()].filter(m=>[...m].some(([d,c])=>d!==Q&&c>1)).length;
 let radiusSquared=[...A,...B].reduce((v,p)=>{let n=norm([p.x,p.y]);return n>v?n:v},0n);
 return{g,n:A.length,K:D.size,edges:A.length*B.length,primitive:G===1n,minPin,nonunitPins,selected: String(selected),selectedEdges,zeroPinSelected:pins.get(0).get(selected)||0,unitEdges,strictSubperiod:100n*radiusSquared<Q*Q,control};
 }
 let records=[];for(let s of stars.stars){let rows=setup(s),a=count(rows,s.r,s.M),rot=rows.map(z=>z.slice());rot[1]=[-rot[1][1],rot[1][0],rot[1][2]];let b=count(rot,s.r,s.M,true);assert(a.K===56&&b.K===57&&a.minPin===11&&b.minPin===12&&a.nonunitPins===2&&b.nonunitPins===0&&a.zeroPinSelected===2&&a.primitive&&b.primitive,"Python comparison");records.push({r:s.r,M:s.M,construction:a,control:b})}
 // Keep a common five-row resonance and append super-separated squarefree blocks.
 let seed=stars.stars.find(s=>s.r===241&&s.M===205),rows=setup(seed),tails=[],p=263n;
 const prime=n=>{if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true};
 for(let h=0;h<=3;h++){let a=count(rows,seed.r,seed.M),rot=rows.map(z=>z.slice());rot[1]=[-rot[1][1],rot[1][0],rot[1][2]];let b=count(rot,seed.r,seed.M,true);let expected=1+(3**a.g-(-1)**a.g)/4-a.g;assert(a.K===expected-1&&b.K===expected&&a.nonunitPins===2**(h+1)&&a.zeroPinSelected===2&&a.primitive&&b.primitive,"tail formula");tails.push({h,construction:a,control:b,rows:rows.map(z=>z.map(String))});if(h===3)break;let P=rows.reduce((v,z)=>v*z[2],1n),q=1n,alpha=[1n,0n],bound=4n*BigInt(rows.length)**2n*P*P;while(q<=bound){while(p%4n!==1n||!prime(p)||P%p===0n)p++;q*=p;alpha=mul(alpha,split(p));p++}let z=mul(alpha,alpha);rows.push([...z,q])}
 return{records,tails,completeEdges:records.reduce((t,r)=>t+r.construction.edges+r.control.edges,0)+tails.reduce((t,r)=>t+r.construction.edges+r.control.edges,0)};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(require('path').join(__dirname,'stars.json'),'utf8'))),null,2));
