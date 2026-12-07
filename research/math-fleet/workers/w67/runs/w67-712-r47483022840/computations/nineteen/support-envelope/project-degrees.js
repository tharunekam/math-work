function histograms19(k){const hist=Array(8).fill(0),us=[-3,-2,-1,0,1,2,3,4],spec=[-3,-2,-1,2,3],out=[];function next(j,kleft,n,sum){if(j===spec.length){if(kleft)return;const n1=11-sum,n0=19-n-n1;if(n0<0||n1<0)return;hist[3]=n0;hist[4]=n1;out.push(hist.slice());return;}const u=spec[j],ix=u+3,w=u*(u-1)/2;for(let a=0;a*w<=kleft&&a+n<=19;a++){hist[ix]=a;next(j+1,kleft-a*w,n+a,sum+a*u);}hist[ix]=0;}next(0,k,0,0);return out;}
function profiles19(hist,k){
 const types=hist.flatMap((n,i)=>Array(n).fill(i-3)),H=44-k,options={};
 for(const u of new Set(types)){const others=types.slice();others.splice(others.indexOf(u),1);const possible=Array.from({length:19},()=>new Set);possible[0].add(0);for(const w of others)for(let j=17;j>=0;j--)for(const x of possible[j])possible[j+1].add(x+w);
 const V=[];for(let t=0;t<=Math.min(12,5-u);t++)for(let D=0;D<=15;D++){
  const a=7-t-u+D,d=6+u;if(a<0||a+d>18||3*D<2*t-3)continue;
  const rs=[];for(const r of possible[a]){
   const h=13+4*t-u-u*(u-1)/2-5*D-r,EE=484-t,AA=112+t-D,h18=H-h;
   if(h<0||h18<0||EE-h18>452||816-EE-h18<6*AA-378||816-EE-h18<5*AA-270)continue;
   const F19=574-H,s=90+t-h;if(F19+s+2*d+a-18>630)continue;
   rs.push(r);
  }if(rs.length)V.push([t,D,rs]);
 }options[u]=V;
 }
 const off=80,width=240,mask=(1n<<BigInt(width))-1n;let state=new Map([[0,1n<<BigInt(off)]]);
 for(const u of types){const next=new Map;for(const [key,bits] of state){const t0=key>>4,d0=key&15;for(const [t,D,rs] of options[u]){
  if(t+t0>12||D+d0>15)continue;const k2=(t+t0)*16+(d0+D);let v=next.get(k2)||0n;for(const r of rs){v|=r<0?bits>>BigInt(-r):(bits<<BigInt(r))&mask;}next.set(k2,v);
 }}state=next;}const bits=state.get(12*16+15)||0n,target=77+2*k;
 return {feasible:!!(bits&(1n<<BigInt(off+target))),dimensions:Object.fromEntries(Object.entries(options).map(([k,v])=>[k,v.length])),r:[...Array(240).keys()].filter(i=>bits&(1n<<BigInt(i))).map(i=>i-off).filter(x=>x>0)};
}