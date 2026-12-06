import {makeCurve} from './group.mjs';
function gramBounds(box) {
  const n=Math.max(...box.map(row=>row[1]))+1,S=Array.from( {
    length:n
  },()=>Array(n)),errors=Array(n).fill(0);
  for(const [i,j,l,u]of box) {
    S[i][j]=S[j][i]=BigInt(l+u);
    errors[i]+=u-l;
    if(i!==j)errors[j]+=u-l;
  }
  const err=BigInt(Math.max(...errors));
  for(let i=0;i<n;i++)S[i][i]-=err;
  function det(z) {
    if(!z.length)return 1n;
    return z[0].reduce((v,a,i)=>v+(i%2?-1n:1n)*a*det(z.slice(1).map(r=>r.filter((_,j)=>j!==i))),0n);
  }
  const out=[];
  for(let k=1;k<=n;k++) {
    const rest=Array.from( {
      length:n-k
    },(_,i)=>k+i),D=det(rest.map(i=>rest.map(j=>S[i][j]))),q=[];
    if(D<=0n)throw Error('Gram pivot');
    for(let i=0;i<k;i++)for(let j=i;j<k;j++) {
      const rows=[i,...rest],cols=[j,...rest],N=det(rows.map(r=>cols.map(c=>S[r][c])));
      const lo=N>=0n?N/D:-((-N+D-1n)/D),hi=-(-N>=0n?(-N)/D:-((N+D-1n)/D));
      q.push([i,j,Number(lo),Number(hi)]);
    }
    out.push(q);
  }
  return out;
}

function searchCharts(cfg,box,log,Cplus){
 const {gs,roots,gcd,add}=makeCurve(cfg),[,p,q]=roots,n=gs.length,m=log.coefficientBound,schur=gramBounds(box);
 const scale=1000000000000n,T=10n**BigInt(log.precision),D=BigInt(log.inversePeriodCeiling),theta=log.absoluteDoubledAngles.map(([l,h],i)=>{const r=BigInt(l)*scale/T;if(r!==BigInt(h)*scale/T)throw Error('phase precision');return Number(r)*log.signs[i];});
 const bins=Array.from({length:46},(_,k)=>Math.ceil(Number(scale)/2**k)),w=Array(n).fill(0);
 function hmax(z){return Number((4164n*BigInt(z.toString(2).length)+1000n*BigInt(Cplus))*2000000n/6000n+1n);}
 const global=hmax(BigInt(log.phases.at(-1).zBound)),phaseMax=bins.map((_,k)=>hmax(q+(2n*D*2n**BigInt(k))**2n));
 const powers=gs.map(P=>{const pos=[null,P];for(let i=2;i<=m;i++)pos.push(add(pos[i-1],P));return Array.from({length:2*m+1},(_,i)=>{const j=i-m,R=pos[Math.abs(j)];return j<0?[R[0],-R[1],R[2]]:R;});});
 const row={roots:[String(p),String(q)],coefficientBound:m,visited:Array(n+1).fill(0),exactWords:0,finite:0,eligible:[]},keys=new Set();
 function point(num,den,t){if(!den)return;if(den<0n){den=-den;num=-num;}const v=gcd(num,den);num/=v;den/=v;row.finite++;if(num<=2n*q*den||q*(q-p)*den*den>=p*num)return;
  const key=num+'/'+den;if(keys.has(key))throw Error('abscissa repeat');keys.add(key);row.eligible.push([w.slice(),t,String(num),String(den)]);
 }
 function loop(i,active){
  row.visited[i]++;let h=0;
  if(i){for(const [a,b,l,u] of schur[i-1]){const z=w[a]*w[b]*(a===b?1:2);h+=z*(z<0?u:l);}if(!Number.isSafeInteger(h))throw Error('matrix arithmetic');if(h>=global)return;}
  if(i<n){for(let j=active?-m:0;j<=m;j++){w[i]=j;loop(i+1,active||j!==0);}return;}
  if(!active)return;
  let a=0,e=0;for(let j=0;j<n;j++){a+=theta[j]*w[j];e+=Math.abs(w[j]);}if(!Number.isSafeInteger(a))throw Error('phase integer');
  const s=Number(scale),v=(a%s+s)%s,dist=Math.min(v,s-v)-e;
  if(dist>0){let k=0;while(k<bins.length&&dist<bins[k])k++;if(k===bins.length)throw Error('phase range');if(h>=phaseMax[k])return;}
  row.exactWords++;let P=null;for(let j=0;j<n;j++)P=add(P,powers[j][w[j]+m]);
  if(!P)throw Error('dependent generators');const[x,y,z]=P,d=z*z;point(x,d,-1);
  for(let t=0;t<3;t++){const r=roots[t],b=x-r*d;point(r*b+d*(r-roots[(t+1)%3])*(r-roots[(t+2)%3]),b,t);}
 }
 loop(0,false);return row;
}
export {searchCharts};
