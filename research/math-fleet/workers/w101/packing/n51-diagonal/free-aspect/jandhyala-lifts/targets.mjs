/** Enumerate square and almost-square outer frames through the requested cap. A single necessary row congruence filters the meet-in-the-middle assignments, after which all coordinates and geometry are checked exactly. */
export function enumerateTargets(G,inv,delta,cap=512) {
 if(![0,-1].includes(delta))throw Error("Expected square or oblong mode");
 const D=Math.abs(Number(inv.den)), B=inv.num.map(r=>r.map(v=>Number(v)*Math.sign(Number(inv.den)))),m=B.length-1,n=B.length,s=m>>1;
 if(m>42||D<1||B.flat().some(v=>!Number.isSafeInteger(v)))throw Error('Unsupported integer range');
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);let pivot=B.findIndex(r=>r.some(w=>gcd(w,D)===1));if(pivot<0)pivot=B.map((r,i)=>[r.reduce((g,x)=>gcd(g,x),D),i]).sort((a,b)=>a[0]-b[0])[0][1];
 const row=B[pivot],mod=x=>((x%D)+D)%D, gl=(a,b)=>b?gl(b,a%b):Math.abs(a);const squareParity=B.map((r,i)=>[i,mod(r.slice(0,-1).reduce((s,a)=>s+a,0))%2]).filter(r=>r[1]===1).map(r=>r[0]);
 function half(start,length){const num=1<<length,table=new Int32Array(num*n);for(let i=0;i<n;i++)table[i]=-B[i].slice(start,start+length).reduce((v,b)=>v+b,0);
 for(let k=1;k<num;k++){const bit=k&-k,col=start+31-Math.clz32(bit),prev=(k-bit)*n;for(let i=0;i<n;i++){let v=table[prev+i]+2*B[i][col];if(v>2147483647||v< -2147483648)throw Error('Signed half-vector overflow');table[k*n+i]=v;}}
 return table;}
 if(delta===0&&D%2===0&&squareParity.length)return {parity_obstruction:true,determinant:D,pivot_row:pivot,patterns:2**m,out:[]};
 const L=half(0,s),R=half(s,m-s),buckets=Array.from({length:D},()=>[]);for(let i=0;i<1<<s;i++)buckets[mod(L[i*n+pivot])].push(i);
 const x=new Int32Array(n),signatures=new Set(),outputs=[],sizes={},counts={congruent:0,all_integral:0,positive_oblongs:0,distinct_subtiles:0,geometrically_valid:0,within_cap:0};
 const p=(i,sign)=>i<0?0:x[i]*sign;
 for(let j=0;j<(1<<(m-s));j++){const off=j*n;for(let i of buckets[mod(-delta*row[m]-R[off+pivot])]){counts.congruent++;const oi=i*n;let valid=true;const outer=(L[oi+G.endx]+R[off+G.endx]+delta*B[G.endx][m])/D;if(Math.abs(outer)>cap+1||delta===0&&outer<=0)continue;
 for(let t=0;t<n;t++){const v=L[oi+t]+R[off+t]+delta*B[t][m];if(v%D){valid=false;break;}x[t]=v/D;}if(!valid)continue;counts.all_integral++;
 const sign=x[G.endx]>0?1:-1,W=x[G.endx]*sign,H=x[G.endy]*sign;
 if(W<=0||H<=0||Math.abs(W-H)!==Math.abs(delta))continue;
 const ids=[],boxes=[],pool=new Set();let area=0,unique=true;
 for(let l=0;l<m;l++){const [a,b,c,d]=G.regions[l],X=p(a,sign),Y=p(c,sign),w=p(b,sign)-X,h=p(d,sign)-Y,k=Math.min(w,h);
 if(w<=0||h<=0||Math.abs(w-h)!==1||X<0||Y<0||X+w>W||Y+h>H){valid=false;break;}
 if(pool.has(k))unique=false;pool.add(k);ids.push(k);boxes.push([X,Y,w,h]);area+=w*h;}
 if(!valid)continue;counts.positive_oblongs++;if(!unique)continue;counts.distinct_subtiles++;if(area!==W*H)continue;
 for(let a=0;a<m&&valid;a++)for(let b=0;b<a;b++){let [u,v,w,h]=boxes[a],[u2,v2,w2,h2]=boxes[b];if(!(u+w<=u2||u2+w2<=u||v+h<=v2||v2+h2<=v)){valid=false;break;}}
 if(!valid)continue;counts.geometrically_valid++;const K=Math.min(W,H);sizes[K]=(sizes[K]||0)+1;if(K>cap)continue;
 counts.within_cap++;let mask=0n;for(let k of ids)mask|=1n<<BigInt(k-1);const hex=mask.toString(16),key=K+'/'+hex;if(!signatures.has(key)){signatures.add(key);outputs.push([K,hex,i,j,sign]);}
 }}
 return {variables:n,tiles:m,delta,limit:cap,determinant:D,pivot_row:pivot,possible_patterns:2**m,square_parity_rows:squareParity,counts,parent_frequencies:sizes,out:outputs};
}

