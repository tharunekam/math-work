export function singularTargets(G,inv,limit=512){
 const sign=Math.sign(Number(inv.den)),D=Math.abs(Number(inv.den)),B=inv.num.map(row=>row.map(v=>sign*Number(v))),m=G.regions.length,s=m>>1,n=m+1;
 if(B[G.endy][m]!==D||B[G.endx][m]!==D||B.flat().some(x=>!Number.isSafeInteger(x)))throw Error('Unexpected homogeneous system');
 const mod=x=>(x%D+D)%D;const gcd=(a,b)=>b?gcd(b,a%b):a;
 const pivot=B.map((r,i)=>[gcd(Math.abs(r[m]),D),i]).sort((a,b)=>a[0]-b[0])[0][1];
 const widths=new Map();for(let W=1;W<=limit+1;W++){const key=mod(W*B[pivot][m]);if(!widths.has(key))widths.set(key,[]);widths.get(key).push(W);}
 function halves(start,k){const a=new Int32Array((1<<k)*n);for(let d=0;d<n;d++)a[d]=-B[d].slice(start,start+k).reduce((p,v)=>p+v,0);for(let bits=1;bits<(1<<k);bits++){const one=bits&-bits,idx=(bits-one)*n,j=start+31-Math.clz32(one);for(let d=0;d<n;d++){const v=a[idx+d]+2*B[d][j];if(v>2147483647||v< -2147483648)throw Error('overflow');a[bits*n+d]=v;}}return a;}
 const L=halves(0,s),R=halves(s,m-s),map=new Map();
 for(let l=0;l<(1<<s);l++){const key=L[l*n+G.endy];if(!map.has(key))map.set(key,[]);map.get(key).push(l);}
 const masks=[new Map(),new Map()],x=new Int32Array(n),val=i=>i<0?0:x[i];let outerSignPairs=0,widthTrials=0,integral=0,physical=0;
 for(let r=0;r<(1<<(m-s));r++){const ro=r*n;for(const delta of [-1,0,1]){const candidates=map.get(delta*D-R[ro+G.endy]);if(!candidates)continue;
  for(const l of candidates){outerSignPairs++;const lo=l*n,ws=widths.get(mod(-L[lo+pivot]-R[ro+pivot]));if(!ws)continue;
   for(const W of ws){const H=W+delta,K=Math.min(W,H);if(K<1||K>limit)continue;widthTrials++;
    let ok=true;for(let j=0;j<n;j++){const v=L[lo+j]+R[ro+j]+W*B[j][m];if(v%D){ok=false;break;}x[j]=v/D;}if(!ok)continue;integral++;
    const tiles=[];let mask=0n,area=0;
    for(const [a,b,c,d] of G.regions){const X=val(a),Y=val(c),w=val(b)-X,h=val(d)-Y,k=Math.min(w,h);if(k<=0||Math.abs(w-h)!==1||X<0||Y<0||X+w>W||Y+h>H){ok=false;break;}
     const bit=1n<<BigInt(k-1);if(mask&bit){ok=false;break;}mask|=bit;tiles.push([k,X,Y,w,h]);area+=w*h;}
    if(!ok||area!==W*H)continue;
    for(let i=0;i<m&&ok;i++)for(let j=0;j<i;j++){const [,a,b,w,h]=tiles[i],[,c,d,v,z]=tiles[j];if(a<c+v&&c<a+w&&b<d+z&&d<b+h){ok=false;break;}}
    if(!ok)continue;physical++;const hex=mask.toString(16),bucket=masks[Number(delta!==0)],key=K+'/'+hex;
    if(!bucket.has(key))bucket.set(key,{record:[K,hex,l,r,W,H],geometry:[W,H,tiles]});
   }
  }
 }}
 return {sideLimit:limit,tiles:m,pivot,determinant:D,outerSignPairs,widthTrials,integral,physical,squares:[...masks[0].values()],oblongs:[...masks[1].values()]};
}
