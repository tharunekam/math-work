function periodCatalog(Q){
 const min=new Uint32Array(2*Q+8);for(let q=2;q<min.length;q++)if(!min[q]){min[q]=q;if(q*q<min.length)for(let j=q*q;j<min.length;j+=q)if(!min[j])min[j]=q}
 function fp(k,q){let f=0,g=1,h=2**Math.floor(Math.log2(k||1));for(;h>=1;h/=2){const bit=k>=h;if(bit)k-=h;const x=f*((2*g-f+q)%q)%q,y=(f*f+g*g)%q;if(bit){f=y;g=(x+y)%q}else{f=x;g=y}}return [f,g]}
 const table=[];for(let q=3;q<=Q;q+=2)if(min[q]===q){let P=q===5?20:q%5===1||q%5===4?q-1:2*(q+1);let n=P;while(n>1){const k=min[n];while(n%k===0)n/=k;while(P%k===0){const a=fp(P/k,q);if(a[0]||a[1]!==1)break;P/=k}}
 let val=fp(P,q);if(val[0]||val[1]!==1)throw Error("period "+q);table.push([q,P])}return table}
function extendScreen(root,catalog,choices,maxSteps){
 let L=BigInt(root.L),ord=root.ordinary_indices.map(BigInt),sq=root.squared_indices.map(BigInt),used=new Set(root.selected.map(z=>z.q)),steps=[],C=BigInt(root.crt),M=BigInt(root.modulus);
 function fp(k,q){let a=0,b=1;for(const bit of k.toString(2)){const x=a*((2*b-a+q)%q)%q,y=(a*a+b*b)%q;[a,b]=bit==='0'?[x,y]:[y,(x+y)%q]}return a}
 function pow(x,e,q){let s=1;while(e){if(e%2)s=s*x%q;x=x*x%q;e=Math.floor(e/2)}return s}
 function sqrt(a,q){if(!a||pow(a,(q-1)/2,q)!==1)return 0;if(q%4===3)return pow(a,(q+1)/4,q);let u=q-1,s=0;while(u%2===0){s++;u/=2}let z=2;while(pow(z,(q-1)/2,q)!==q-1)z++;let c=pow(z,u,q),r=pow(a,(u+1)/2,q),t=pow(a,u,q);while(t!==1){let i=1,v=t*t%q;while(v!==1){v=v*v%q;i++}const b=pow(c,2**(s-i-1),q);r=r*b%q;c=b*b%q;t=t*c%q;s=i}return Math.min(r,q-r)}
 const byPeriod=new Map;for(const [q,P]of catalog){if(!byPeriod.has(P))byPeriod.set(P,[]);byPeriod.get(P).push(q)}
 function attempt(mult){const period=L*BigInt(mult),pts=[];for(let k=0;k<mult;k++){for(const j of ord)pts.push([0,j+BigInt(k)*L]);for(const j of sq)pts.push([1,j+BigInt(k)*L])}const available=[];
 for(const [P,qs] of byPeriod){if(period%BigInt(P))continue;for(const q of qs){if(used.has(q))continue;const byV=new Map;for(let i=0;i<pts.length;i++){const [kind,j]=pts[i],v=fp(Number(j%BigInt(P)),q),w=kind?((v*v-9)%q+q)%q:(v-2+q)%q;if(w){if(!byV.has(w))byV.set(w,[]);byV.get(w).push(i)}}for(const [v,ids]of byV){const r=sqrt(v,q);if(r)available.push({q,P,v,r,ids})}}}
 const alive=new Uint8Array(pts.length).fill(1),picked=[],local=new Set;while(true){let best=null,top=0;for(const a of available){if(local.has(a.q))continue;let score=0;for(const i of a.ids)if(alive[i])score+=pts[i][0]?1:2;if(score>top){best=a;top=score}}if(!best)break;local.add(best.q);for(const i of best.ids)alive[i]=0;picked.push({q:best.q,period:best.P,m:best.r,m2:best.v})}
 const o=[],s=[];for(let i=0;i<pts.length;i++)if(alive[i]){(pts[i][0]?s:o).push(pts[i][1])}return {mult,picked,o,s,weight:o.length*2+s.length}}
 for(let it=0;it<maxSteps;it++){let best=null;for(const ell of choices){let t=attempt(ell);if(t.o.length!==2||t.s.length!==4)continue;
 const quality=Math.log(ell)/(t.picked.reduce((x,a)=>x+Math.log(a.q),0)||1);if(!best||quality>best.quality)best={t,quality}}
 if(!best)break;const {mult,picked,o,s}=best.t;L*=BigInt(mult);ord=o;sq=s;for(const z of picked){used.add(z.q);const q=BigInt(z.q);const inv=BigInt(pow(Number(M%q),z.q-2,z.q)),k=((BigInt(z.m)-C%q+q)*inv)%q;C+=k*M;M*=q}
 steps.push({mult,period:String(L),additional:picked,ordinary:ord.map(String),square:sq.map(String),crt:String(C),modulus:String(M)})}
 return {initial_period:root.L,cap:catalog.at(-1)[0],steps,final_period:String(L),final_modulus:String(M),final_crt:String(C),total_primes:used.size}
}
module.exports={periodCatalog,extendScreen};
