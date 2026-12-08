function nonaxisGaps(mInput,parity){
 const m=BigInt(mInput),cap=2n*m,V=4100n*cap,f=[0n,1n];while(f.at(-1)<=4n*V)f.push(f.at(-1)+f.at(-2));
 const fibSet=new Set(f.slice(2)),sq=f.map(x=>x*x),sqSet=new Set(sq.slice(2));
 function upper(a,x){let l=2,h=a.length;while(l<h){const u=(l+h)>>1;if(a[u]<=x)l=u+1;else h=u}return l}
 function axis(d){const k=upper(f,d);if(fibSet.has(f[k]-d)||fibSet.has(f[k+1]-d))return true;const j=upper(sq,d);return sqSet.has(sq[j]-d)}
 function allowed(i,j){return Boolean(f[i]%2n||f[j]%2n)&&Number((f[i]+sq[j])%2n)===parity}
 const heap=[];function smaller(a,b){return a.v<b.v||a.v===b.v&&a.j<b.j}
 function push(o){let i=heap.length;heap.push(o);while(i){const p=(i-1)>>1;if(!smaller(o,heap[p]))break;heap[i]=heap[p];i=p}heap[i]=o}
 function nextRow(i,j){while(f[i]+sq[j]<=V&&!allowed(i,j))i++;if(f[i]+sq[j]<=V)push({i,j,v:f[i]+sq[j]})}
 for(let j=2;sq[j]<V;j++){if(parity===0&&f[j]%2n===0n)continue;nextRow(2,j)}
 function drop(){let result=heap[0],last=heap.pop();if(heap.length){let i=0;for(;;){let l=i*2+1;if(l>=heap.length)break;let r=l+1,p=r<heap.length&&smaller(heap[r],heap[l])?r:l;if(!smaller(heap[p],last))break;heap[i]=heap[p];i=p}heap[i]=last}return result}
 const vals=[],tags=[];while(heap.length){const top=drop();if(vals.at(-1)!==top.v){vals.push(top.v);tags.push(top.i>=2*top.j?top.i:-top.j)}nextRow(top.i+1,top.j)}
 const N=vals.length,st=new Int32Array(N),en=new Int32Array(N);for(let j=0;j<N;){let k=j+1;while(k<N&&tags[k]===tags[j])k++;for(let x=j;x<k;x++){st[x]=j;en[x]=k}j=k}
 const levels=Array.from({length:11},(_,k)=>m**BigInt(k));function root10(b){let k=1n<<BigInt(Math.ceil(b.toString(2).length/10));while(k**10n>b){let z=(9n*k+b/k**9n)/10n;if(z>=k){k--;break}k=z}while((k+1n)**10n<=b)k++;while(k**10n>b)k--;return k}
 const cut=levels.map(root10),modes=[Array(11).fill(0),Array(11).fill(0),Array(11).fill(0)],miss=[0,0];let tested=0,skipped=0,count=0,smallestLower=null,smallestUpper=null,totalRatios=[0,0];
 function neigh(i,dir){let j=i+dir;while(j>=0&&j<N){if(tags[i]===tags[j]){let z=dir<0?st[j]-1:en[j];skipped+=Math.abs(z-j);j=z;continue}const d=dir<0?vals[i]-vals[j]:vals[j]-vals[i];tested++;if(!axis(d))return d;j+=dir}return null}
 for(let i=0;i<N&&vals[i]<=cap;i++){count++;const u=vals[i],low=neigh(i,-1),high=neigh(i,1);if(low===null)miss[0]++;if(high===null)miss[1]++;const dd=low===null?high:high===null?low:low<high?low:high;
  for(const [j,d] of [low,high,dd].entries())for(let k=0;k<=10;k++)if(d===null||d>cut[k])modes[j][k]++;
  for(const [j,d]of [low,high].entries())if(d!==null){if(u>54888134n*d)throw Error("universal height violation");let a=j?smallestUpper:smallestLower;if(!a||d*BigInt(a.u)<BigInt(a.d)*u){const z={u:String(u),d:String(d)};if(j)smallestUpper=z;else smallestLower=z}}
 }
 if(miss[1])throw Error("insufficient upper reach");
 return {m:String(m),parity,original:count,comparison_shift_count:N,geometric_scope:"same-parity nonaxis differences only; unrestricted eligible alternative indices",tenfold_thresholds:cut.map(String),lower_longer:modes[0],upper_longer:modes[1],nearer_longer:modes[2],missing:miss,checked_differences:tested,skipped_same_coordinate:skipped,smallest_relative_gap:[smallestLower,smallestUpper],exit:0};
}
if(require.main===module){const m=process.argv[2];console.log(JSON.stringify([nonaxisGaps(m,0),nonaxisGaps(m,1)],null,2))}
