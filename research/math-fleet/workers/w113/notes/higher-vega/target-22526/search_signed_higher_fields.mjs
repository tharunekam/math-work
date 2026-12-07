// Numerical proposal routines; acceptance uses the standalone exact integer checker.
export function completeField(z,fields,id,terms){
 const {raw,old,lot,K,n,weights,T,Q,sum,hood,dot,output,BY,BS}=z,v=raw[id],s=sum(v),h=fields.length;
 const F=new Float64Array(n*h),norm=new Float64Array(n);
 for(let j=0;j<n;j++)for(let k=0;k<h;k++){const f=Math.sqrt(fields[k][0]/old.square_denominator)*fields[k][1][j]/127;F[j*h+k]=f;norm[j]+=f*f;}
 const a=new Float64Array(Q),parts=terms||[[1,null]],R=sum(parts.map(x=>x[0]));let self=0;
 for(let [amt,codes]of parts)for(let k=0;k<K;k++){let y;if(!codes)y=output(v,s,lot[k]);else{let c=codes[k],p=c%13,m=Math.floor(c/13);y=v.map((x,i)=>2*x*(m>>i&1));if(p<12)y[p]=s-sum(y);}const g=hood(y),w=weights[k]*amt/R;self+=w*dot(y,g);for(let i=0;i<12;i++)a[12*k+i]+=w*g[i];}
 const selfSlack=1-25*self/(4*T*s*s);if(selfSlack<1e-6)return null;const bound=new Float64Array(n);
 for(let j=0;j<n;j++){let q=0,start=j*Q;for(let k=0;k<Q;k++)q+=a[k]*BY[start+k];bound[j]=1-25*q/(4*T*s*BS[j])-1e-5;}
 let ordered=Array.from({length:n},(_,j)=>j).sort((i,j)=>bound[i]-bound[j]),x=new Float64Array(h),dual=new Float64Array(n);
 for(let pass=0;pass<125;pass++){let worst=0;for(let j of ordered){let r=-bound[j],start=j*h;for(let k=0;k<h;k++)r+=F[start+k]*x[k];worst=Math.max(worst,r);const d=Math.max(-dual[j],r/norm[j]);if(Math.abs(d)>1e-12){dual[j]+=d;for(let k=0;k<h;k++)x[k]-=d*F[start+k];}}
 if(x.reduce((s,a)=>s+a*a,0)>1.5*selfSlack&&pass>8)break;
 if(worst<5e-6){const y=Array.from(x,(q,k)=>Math.round(q/Math.sqrt(fields[k][0]/old.square_denominator)*127000)),cost=y.reduce((a,q,k)=>a+fields[k][0]/old.square_denominator*(q/127000)**2,0);if(cost>=selfSlack-1e-6)continue;let lo=2;for(let j=0;j<n;j++){let a=bound[j]+1e-5;for(let k=0;k<h;k++)a-=fields[k][0]*fields[k][1][j]*y[k]/(old.square_denominator*127**2*1000);lo=Math.min(lo,a);}if(lo>4e-6)return{id,field:y,...(terms?{terms}:{})};}}
 return null;
}

export function signedGroups(r,apices){
 const n=apices.length,d=r.diag.map(([a,b])=>Number(a)/Number(b)),E=r.negative.map(([i,j,a,b])=>[i,j,-Number(a)/Number(b)/Math.sqrt(d[i]*d[j]),-Number(a)/Number(b)]).filter(x=>x[3]>0);
 let seed=321337;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};
 function select(fixed,needed){let on=new Uint8Array(n).fill(1),x=new Float64Array(n).fill(1),z=new Float64Array(n);
 for(let it=0;it<n;it++){let rho=0;
 for(let step=0;step<20;step++){for(let i=0;i<n;i++)z[i]=on[i]?(.3*x[i]+.00001):0;for(let [i,j,a]of E)if(on[i]&&on[j]){z[i]+=a*x[j];z[j]+=a*x[i];}rho=Math.max(...z);for(let i=0;i<n;i++)x[i]=z[i]/rho;}
 if(rho<1.235){let v=new Float64Array(n).fill(1);for(let step=0;step<100;step++){let w=new Float64Array(n).fill(1);for(let [i,j,a,c]of E)if(on[i]&&on[j]){w[i]+=1.02*c*v[j]/d[i];w[j]+=1.02*c*v[i]/d[j];}v=w;if(step%5===4){let k=Array.from(v,a=>Math.max(1,Math.round(32*a))),q=d.map((a,i)=>a*k[i]);for(let[i,j,a,c]of E)if(on[i]&&on[j]){q[i]-=c*k[j];q[j]-=c*k[i];}if(q.every((a,i)=>!on[i]||a>1e-4)){let J=Array.from({length:n},(_,i)=>i).filter(i=>on[i]);return {J,k};}}}}
 let idx=-1,val=-1;for(let i=0;i<n;i++)if(on[i]&&i!==fixed){let g=x[i]*(.85+.3*rand())*(needed.has(i)?.55:1);if(g>val){val=g;idx=i;}}if(idx<0)throw Error('removal');on[idx]=0;x.fill(1);}throw Error('no group');}
 let need=new Set(Array.from({length:n},(_,i)=>i)),groups=[];
 while(need.size){let best=null,score=-1,remain=[...need];for(let k=0;k<4;k++){const q=select(k?remain[Math.floor(rand()*remain.length)]:-1,need),v=q.J.reduce((s,i)=>s+(need.has(i)?1000:1),0);if(v>score){best=q;score=v;}}groups.push({ids:best.J.map(i=>apices[i].id),scale:best.J.map(i=>best.k[i])});for(let i of best.J)need.delete(i);}return groups;
}
