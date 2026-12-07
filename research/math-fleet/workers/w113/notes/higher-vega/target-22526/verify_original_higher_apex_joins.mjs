function clipping(graph,old) {
 const A=[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664],dim=12,bit=(m,j)=>m>>j&1,
 idx=Array.from({length:dim},(_,j)=>j),vect=f=>idx.map(f),owner=668,flag=graph.flag;
 let independ=[];for(let m=0;m<4096;m++){if(idx.every(j=>!bit(m,j)||!(m&A[j])))independ.push(m)}
 const max=independ.filter(m=>idx.every(j=>bit(m,j)||(m&A[j]))),sub=independ.filter(m=>!(m&~flag)),maxsub=sub.filter(m=>!sub.some(q=>q!==m&&!(m&~q)));
 const rows=idx.map(j=>vect(i=>+(i===j)));for(const m of max)rows.push(vect(i=>2-5*bit(m,i)));
 for(const m of max)if(m!==owner)rows.push(vect(i=>bit(owner,i)-bit(m,i)));
 for(const j of idx)if(!bit(owner,j))rows.push(vect(i=>(bit(flag,j)?1:-1)*(10*bit(owner,i)-3-5*bit(A[j]&owner,i))));
 for(const m of maxsub)rows.push(vect(i=>1-2*bit(owner|m,i)));
 const [a,b]=old.cap.split('/').map(Number),cut=vect(i=>a-b*bit(owner,i)),V=graph.extremeRays,R=V.length,
 signs=V.map(v=>v.reduce((z,x,i)=>z+x*cut[i],0)),act=V.map(()=>0n),inc=rows.map(()=>0n),rbit=rows.map((_,i)=>1n<<BigInt(i)),vbit=V.map((_,i)=>1n<<BigInt(i));
 for(let j=0;j<rows.length;j++)for(let i=0;i<R;i++){const z=rows[j].reduce((s,x,l)=>s+x*V[i][l],0);if(z<0)throw Error('bad old cone');if(!z){act[i]|=rbit[j];inc[j]|=vbit[i]}}
 const all=(1n<<BigInt(R))-1n,edges=new Map(),result=new Map(V.filter((x,i)=>signs[i]>=0).map(v=>[v.join(','),v])),gcd=(a,b)=>b?gcd(b,a%b):a;
 for(let i=0;i<R;i++)if(signs[i]>0)for(let j=0;j<R;j++)if(signs[j]<0){let m=act[i]&act[j],ok=edges.get(m);if(ok===undefined){let original=all,ct=0;for(let k=0;k<rows.length;k++)if(m&rbit[k]){ct++;original&=inc[k];}const half=original&(original-1n);ok=ct>=10&&half!==0n&&(half&(half-1n))===0n;edges.set(m,ok);}if(ok){const n=V[i].map((v,k)=>signs[i]*V[j][k]-signs[j]*v),g=n.reduce(gcd,0),v=n.map(x=>x/g);result.set(v.join(','),v)}}
 const low=[...result.values()].sort((a,b)=>{for(let i=0;i<dim;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
 if(old.rays!==low.length)throw Error('unexpected low geometry '+low.length);return low;
}

function physicalPrepare(graph,base,old){
 const adj=[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664],raw=graph.extremeRays,lot=old.lottery,K=lot.length,n=base.length,weights=lot.map(x=>x[0]),sum=x=>x.reduce((a,b)=>a+b,0),T=sum(weights),Q=K*12;
 function hood(y){let a=new Int32Array(12);for(let i=0;i<12;i++)for(let m=adj[i];m;m&=m-1)a[i]+=y[31-Math.clz32(m&-m)];return a}
 function dot(y,z){let r=0;for(let i=0;i<12;i++)r+=y[i]*z[i];return r}
 function greedy(v,S,p){let left=S,y=new Int32Array(12);for(let j of p){y[j]=Math.min(2*v[j],left);left-=y[j];}return y;}
 function output(v,S,rule){let a=greedy(v,S,rule[1]),b=greedy(v,S,rule[2]);return 2500*(dot(a,hood(a))-dot(b,hood(b)))>4*rule[3]*S*S?b:a;}
 let BY=new Int16Array(n*Q),BS=new Uint16Array(n);for(let i=0;i<n;i++){let v=base[i],S=sum(v);BS[i]=S;for(let k=0;k<K;k++)BY.set(output(v,S,lot[k]),i*Q+12*k);}
 return {raw,base,old,lot,K,n,adj,weights,T,Q,sum,greedy,hood,dot,output,BY,BS};
}

function auditDefaults(z,flag) {
 const {raw,old,lot,K,n,weights,T,Q,sum,output,hood,dot,BY,BS}=z;
 const [c,d]=old.cap.split('/').map(Number),results=[];
 for(let id=0;id<raw.length;id++){
 const v=raw[id],S=sum(v),alpha=v.reduce((s,w,i)=>s+((668>>i)&1)*w,0);if(d*alpha<=c*S)continue;
 let Y=new Float64Array(Q),V=new Float64Array(Q),self=0;
 for(let k=0;k<K;k++){let y=output(v,S,lot[k]),g=hood(y);if(sum(y)!==S||Array.from(y).some((e,i)=>e<0||e>2*v[i]))throw Error('physical half');Y.set(y,k*12);V.set(Array.from(g,a=>weights[k]*a),k*12);self+=weights[k]*dot(y,g);}
 let violators=0,mx=0,best=1,at=-1;const N=25*self,D=4*T*S*S;for(let i=0;i<n;i++){let m=0,start=i*Q;for(let k=0;k<Q;k++)m+=BY[start+k]*V[k];const a=25*m,b=4*T*S*BS[i];if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b))throw Error('integer bound');if(a>=b)violators++;
 if(a/b>mx/best*(1-1e-13)&&BigInt(a)*BigInt(best)>BigInt(mx)*BigInt(b)){mx=a;best=b;at=i;}}
 results.push({id,strict_self:N<D,self:[N,D],worst:[mx,best,at],violators});
 }
 return {flag,checked_apexes:results.length,results};
}

function deriveDefaultRows(r){return {flag:r.flag,all_higher_original_rays:r.checked_apexes,strict_apices:r.results.filter(q=>q.strict_self&&!q.violators).map(q=>q.id),physical_self_and_worst_lower_cross:r.results.filter(q=>q.strict_self&&!q.violators).map(q=>[q.id,q.self,q.worst])};}


import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const bytes=n=>readFileSync(new URL(n,import.meta.url),'utf8'), hash=s=>createHash('sha256').update(s).digest('hex');
const old=JSON.parse(bytes('signed-price-squares.json')), counts=[];
for(const row of old){
 const flag=row.flag,raw=bytes('sharp-joins-'+flag+'.json'),expected=flag===2?'37a88f5ae6fb3df2cda83e298dd022b130e9650cb7010e00ec2b6e4ff129f522':'caf49ddfa3fb3bf0de67cd1115ab88e00b1fb841b035e660ebb2f319cf3985c2';
 if(hash(raw)!==expected)throw Error('original input digest');
 const graph=JSON.parse(raw),low=clipping(graph,row),orig=JSON.parse(bytes('signed-price-squares-replay.json'));
 if(!orig.some(r=>r.flag===flag&&r.generator_sha256===hash(JSON.stringify(low))))throw Error('original clipped-ray ordering');
 const d=deriveDefaultRows(auditDefaults(physicalPrepare(graph,low,row),flag));counts.push(d);
}
console.log(JSON.stringify(counts,null,2));
