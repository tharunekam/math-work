export function selectFrameBasis(G) {
 const n=G.rows[0].length,pivots=Array(n),chosen=[];
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 function add(raw){
   let row=raw.map(BigInt);
   for(let k=0;k<n;k++){if(row[k]===0n)continue;
     if(!pivots[k]){pivots[k]=row;return true;}
     const a=row[k],b=pivots[k][k];row=row.map((v,i)=>v*b-a*pivots[k][i]);
     const g=row.reduce(gcd,0n);if(g>1n)row=row.map(v=>v/g);
   }return false;
 }
 const width=Array(n).fill(0);width[G.endx]=1;add(width);
 for(let i=0;i<G.regions.length;i++)if(add(G.rows[i]))chosen.push(i);
 return {chosen,fullRank:chosen.length===n-1,matrix:[...chosen.map(i=>G.rows[i]),width]};
}

export function enumerateDiverse(G,basis,inv,limit){
 if(!basis.fullRank)throw Error('More than one free scale');const n=G.rows[0].length,m=n-1,s=m>>1,nTiles=G.regions.length,sgn=Math.sign(Number(inv.den)),den=Math.abs(Number(inv.den));
 const B=inv.num.map(row=>row.map(v=>sgn*Number(v)));if(B.flat().some(v=>!Number.isSafeInteger(v))||m>32)throw Error('Unsupported integer range');
 const mod=x=>(x%den+den)%den,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const pivot=B.map((row,i)=>[gcd(row[m],den),i]).sort((a,b)=>a[0]-b[0])[0][1];
 function halves(start,count){const table=new Int32Array(n*(1<<count));for(let j=0;j<n;j++)table[j]=-B[j].slice(start,start+count).reduce((a,b)=>a+b,0);
   for(let bits=1;bits<1<<count;bits++){const bit=bits&-bits,prev=(bits-bit)*n,c=start+31-Math.clz32(bit);for(let j=0;j<n;j++){const x=table[prev+j]+2*B[j][c];if(!Number.isInteger(x)||x>2147483647||x< -2147483648)throw Error('Half sum overflow');table[bits*n+j]=x;}}return table;}
 const L=halves(0,s),R=halves(s,m-s),byH=new Map(),widths=new Map(),squares=new Map(),oblongs=new Map(),x=new Int32Array(n);let integral=0,physical=0,trials=0;
 for(let l=0;l<1<<s;l++){const key=L[l*n+G.endy];if(!byH.has(key))byH.set(key,[]);byH.get(key).push(l);}
 for(let W=1;W<=limit+1;W++){const key=mod(W*B[pivot][m]);if(!widths.has(key))widths.set(key,[]);widths.get(key).push(W);}
 const C=den-B[G.endy][m],targets=new Map();if(C!==0){for(let W=1;W<=limit+1;W++)for(let delta of [-1,0,1]){const key=den*delta+C*W;if(!targets.has(key))targets.set(key,[]);targets.get(key).push([W,delta]);}}
 function tryFrame(l,r,W,delta){const H=W+delta,K=Math.min(W,H);if(K<1||K>limit)return;trials++;const lo=n*l,ro=n*r;
   for(let j=0;j<n;j++){const v=L[lo+j]+R[ro+j]+W*B[j][m];if(v%den)return;x[j]=v/den;}integral++;
   const val=i=>i<0?0:x[i];if(val(G.endx)!==W||val(G.endy)!==H)throw Error('Outer equation mismatch');
   const tiles=[];let mask=0n,area=0;
   for(const [a,b,c,d]of G.regions){const X=val(a),Y=val(c),w=val(b)-X,h=val(d)-Y,k=Math.min(w,h);if(k<=0||Math.abs(w-h)!==1||X<0||Y<0||X+w>W||Y+h>H)return;
     const bit=1n<<BigInt(k-1);if(mask&bit)return;mask|=bit;tiles.push([k,X,Y,w,h]);area+=w*h;}
   if(area!==W*H)return;for(let i=0;i<nTiles;i++)for(let j=0;j<i;j++){const [,ax,ay,aw,ah]=tiles[i],[,bx,by,bw,bh]=tiles[j];if(ax<bx+bw&&bx<ax+aw&&ay<by+bh&&by<ay+ah)return;}
   physical++;const hex=mask.toString(16),key=K+'/'+hex,book=delta===0?squares:oblongs;if(!book.has(key))book.set(key,{record:[K,hex,l,r,W,H],geometry:[W,H,tiles]});
 }
 for(let r=0;r<1<<(m-s);r++){const right=R[r*n+G.endy];
   if(C===0){for(let delta of [-1,0,1])for(let l of byH.get(den*delta-right)||[])for(let W of widths.get(mod(-L[l*n+pivot]-R[r*n+pivot]))||[])tryFrame(l,r,W,delta);}
   else for(let [key,ls]of byH){const pairs=targets.get(key+right);if(!pairs)continue;for(let l of ls)for(let [W,delta]of pairs)if(mod(L[l*n+pivot]+R[r*n+pivot]+W*B[pivot][m])===0)tryFrame(l,r,W,delta);}
 }
 return {independentSigns:m,tiles:nTiles,determinant:den,homogeneousOuterCoefficient:B[G.endy][m],widthTrials:trials,integralFrames:integral,physicalFrames:physical,squares:[...squares.values()],oblongs:[...oblongs.values()]};
}
