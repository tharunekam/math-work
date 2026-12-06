"use strict";
function tapes(rows,L){
 const co=[];for(let j=0;j<9;j++){let f=new Uint8Array(L);f[0]=1;for(let w=1;w<=9;w++)if(w!==j+1){const v=f.slice();for(let d=w;d<L;d+=w){if(rows[w-1].length<d/w)throw Error("short seed");let s=rows[w-1][d/w-1]==="+"?1:-1;for(let k=d;k<L;k++)v[k]=(v[k]+s*f[k-d])&3;}f=v;}co.push(f);}
 const p=new Uint8Array(10080);p[0]=1;for(let w=1;w<=9;w++)for(let i=w;i<10080;i++)p[i]^=p[i-w];
 return {co,mask(n){let m=p[n%10080]<<9;for(let w=1;w<=9;w++)if(n%w===0)m|=1<<(w-1);return m;}};
}
function produce(seed,N,cap=12000,salt=19){
 const rows=seed.rows,steps=96,raw=Array.from({length:9},()=>[]),state=Array(9).fill(0n),lin=new Int16Array(N+270),cs=new Uint8Array(N+160),den=[1],co=tapes(rows,steps).co;let T=0n,X=0n,rand=salt>>>0;const rnd=()=>{rand=(Math.imul(rand,1664525)+1013904223)>>>0;return rand;};
 for(let w=1;w<=9;w++)for(let k=den.length+w-1;k>=w;k--)den[k]=(den[k]||0)-den[k-w];
 function mark(d,j){const w=j+1,b=BigInt(d),v=(1n|1n<<BigInt(w))<<b,U=T^state[j];X^=(U^U<<BigInt(w))<<b;T^=v;state[j]^=v;lin[d]++;lin[d+w]--; }
 function base(d,cc){let z=(d===0?1:0)-2*lin[d]+4*Number(X>>BigInt(d)&1n);for(let k=1;k<den.length&&k<=d;k++)if(den[k])z-=den[k]*cc(d-k);return z&7;}
 for(let d=0;d<=136;d++){for(let w=1;w<=9;w++)if(d&&d%w===0){let sign=rows[w-1][d/w-1];raw[w-1].push(sign);if(sign==="-")mark(d,w-1);}cs[d]=base(d,k=>cs[k]);if(cs[d]!==((seed.coefficients[d]+8)&7))throw Error("prefix "+d);}
 let a=137,nodes=0,back=0,worst=0,blocks=0,maxTried=136,exceptions=[];
 function go(a,L,cap0){let g=new Uint8Array(L),bits=new Uint16Array(L),cur=0,best=0;for(let k=0;k<L;k++)g[k]=base(a+k,i=>i<a?cs[i]:g[i-a]);
 const spec=Array.from({length:L},(_,i)=>{let allowed=[];for(let j=0;j<9;j++)if((a+i)%(j+1)===0)allowed.push(j);return Array.from({length:1<<allowed.length},(_,k)=>{let m=0;for(let q=0;q<allowed.length;q++)if(k>>q&1)m|=1<<allowed[q];return m;});});
 function toggle(i,m,dir){for(let j=0;m;j++,m>>=1)if(m&1)for(let k=i;k<L;k++)g[k]=(g[k]+dir*2*co[j][k-i])&7;}
 function dfs(i){if(++cur>cap0)return false;if(i===L)return true;best=Math.max(best,i);const opts=spec[i],q=rnd(),start=q>>>12,step=1|((q>>>17)<<1);for(let n=0;n<opts.length;n++){let mask=opts[(start+n*step)&(opts.length-1)],v=(g[i]-2*pop(mask))&7;if(v!==0&&v!==1&&v!==7)continue;toggle(i,mask,-1);bits[i]=mask;if(dfs(i+1))return true;toggle(i,mask,1);if(cur>=cap0)return false;}return false;}
 function pop(x){x=x-(x>>1&0x5555);x=(x&0x3333)+(x>>2&0x3333);return(x+(x>>4)&0xf0f)%255;}
 const ok=dfs(0);nodes+=cur;worst=Math.max(worst,cur);return {ok,g,bits,cur,best};}
 let save=[];
 while(a<=N){let L=Math.min(72,N-a+1),s=go(a,L,cap);maxTried=Math.max(maxTried,a+s.best);
 if(!s.ok){exceptions.push([a,s.best,s.cur]);if(back++>75)break;
 let nback=save.length?1:0;if(nback&&back%7===0)nback=Math.min(4,save.length);if(nback){let w=save[save.length-nback];a=w.a;T=w.T;X=w.X;for(let j=0;j<9;j++){state[j]=w.st[j];raw[j].length=Math.floor((a-1)/(j+1));}lin.set(w.lin,a);save.length-=nback;}continue;}
 const keep=Math.min(L,L===N-a+1?L:40);save.push({a,T,X,st:state.slice(),lin:lin.slice(a,Math.min(N+270,a+300))});if(save.length>6)save.shift();
 for(let i=0;i<keep;i++){let d=a+i;for(let j=0;j<9;j++)if(d%(j+1)===0){let b=s.bits[i]>>j&1;raw[j].push(b?"-":"+");if(b)mark(d,j);}cs[d]=base(d,k=>cs[k]);if(cs[d]!==s.g[i])throw Error("actual verify "+d+" "+[cs[d],s.g[i]]);}
 a+=keep;blocks++;}
 return{checked:a-1,salt,nodes,back,blocks,worst,maxTried,exceptions:exceptions.slice(-12),rows:raw.map(v=>v.join("")),outputs:Array.from(cs.subarray(0,a),v=>v===7?-1:v)};
}
if(require.main===module){const fs=require("fs"),seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),z=produce(seed,20400,24000,19);if(z.checked!==20400)throw Error("incomplete");console.log(JSON.stringify({N:z.checked,negative_nibbles:z.rows.map(s=>{let a="";for(let i=0;i<s.length;i+=4){let x=0;for(let k=0;k<4;k++)if(s[i+k]==="-")x|=1<<k;a+=x.toString(16);}return a;})}));}
