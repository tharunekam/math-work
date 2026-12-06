"use strict";
function tapes(rows,L){
 const co=[];for(let j=0;j<9;j++){let f=new Uint8Array(L);f[0]=1;for(let w=1;w<=9;w++)if(w!==j+1){const v=f.slice();for(let d=w;d<L;d+=w){if(rows[w-1].length<d/w)throw Error("short seed");let s=rows[w-1][d/w-1]==="+"?1:-1;for(let k=d;k<L;k++)v[k]=(v[k]+s*f[k-d])&3;}f=v;}co.push(f);}
 const p=new Uint8Array(10080);p[0]=1;for(let w=1;w<=9;w++)for(let i=w;i<10080;i++)p[i]^=p[i-w];
 return {co,mask(n){let m=p[n%10080]<<9;for(let w=1;w<=9;w++)if(n%w===0)m|=1<<(w-1);return m;}};
}
function block(a,L,tp,cap=150000){
 if(L>tp.co[0].length)throw Error("cofactor range");let lv=[L,L],nodes=[null,null],memo=Array.from({length:L},()=>new Map),peak=2,starts=[];
 function intern(k,c){if(c[1]===c[0]&&c[2]===c[0]&&c[3]===c[0])return c[0];let key=c.join(","),id=memo[k].get(key);if(id!==undefined)return id;if(nodes.length>=cap)throw Error("budget");id=nodes.length;nodes.push(c);lv.push(k);memo[k].set(key,id);return id;}
 let rt=1;try{for(let i=L-1;i>=0;i--){rt=intern(i,[rt,0,0,0]);const mask=tp.mask(a+i);
 for(let j=0;j<10;j++)if(mask>>j&1){const sm=new Map,um=new Map;
 function trans(x){if(x<2)return x;let y=sm.get(x);if(y!==undefined)return y;let k=lv[x],s=j===9?(tp.target?tp.target[k-i]:Number(k===i)):tp.co[j][k-i],c=Array(4);for(let d=0;d<4;d++)c[(d+s)&3]=trans(nodes[x][d]);y=intern(k,c);sm.set(x,y);return y;}
 function union(x,y){if(x===1||y===1)return 1;if(x===0||x===y)return y;if(y===0)return x;if(x>y){let t=x;x=y;y=t;}let key=x+":"+y,z=um.get(key);if(z!==undefined)return z;let k=Math.min(lv[x],lv[y]),c=Array(4);for(let d=0;d<4;d++)c[d]=union(lv[x]===k?nodes[x][d]:x,lv[y]===k?nodes[y][d]:y);z=intern(k,c);um.set(key,z);return z;}
 rt=union(rt,trans(rt));peak=Math.max(peak,nodes.length);
 if(nodes.length>4000){const ll=lv,nn=nodes,ren=new Map;lv=[L,L];nodes=[null,null];memo=Array.from({length:L},()=>new Map);
 function shrink(v){if(v<2)return v;let y=ren.get(v);if(y!==undefined)return y;y=intern(ll[v],nn[v].map(shrink));ren.set(v,y);return y;}rt=shrink(rt);}
 if(rt===1)break;}
 peak=Math.max(peak,nodes.length);if(rt===1){starts.push(a+i);lv=[L,L];nodes=[null,null];memo=Array.from({length:L},()=>new Map);}
 }}catch(e){if(e.message==="budget")return {starts,ok:null,peak:cap};throw e;}return {starts,ok:rt===1,peak};}
function search(a,b,L,tp,cap=150000,maxChecks=20000){
 let seen=new Set,choice=new Map,limit=0,peak=0,min=b;
 function go(end){if(end===a)return true;if(seen.has(end)||seen.size>=maxChecks)return false;seen.add(end);min=Math.min(min,end);const t=Math.max(a,end-L),z=block(t,end-t,tp,cap);peak=Math.max(peak,z.peak);if(z.ok===null)limit++;for(let j=z.starts.length-1;j>=0;j--){const x=z.starts[j];if(go(x)){choice.set(x,end);return true;}}return false;}
 let ok=go(b),path=[];if(ok)for(let i=a;i<b;){const end=choice.get(i);path.push([i,end-i]);i=end;}return{a,b,L,ok,checks:seen.size,limit,peak,min,path};}
function refSize(a,L,tp){if(L>9)throw Error("reference dimension");let size=4**L,low=(size-1)&0x55555555,seen=new Uint8Array(size),list=new Uint32Array(size),cnt=1;seen[0]=1;
 for(let i=L-1;i>=0;i--)for(let j=0;j<10;j++)if(tp.mask(a+i)>>j&1){let v=0;for(let k=i;k<L;k++)v+=4**k*(j===9?Number(i===k):tp.co[j][k-i]);let len=cnt;for(let t=0;t<len;t++){let u=list[t],q=(u^v)^((u&v&low)<<1);if(!seen[q]){seen[q]=1;list[cnt++]=q;}}}return cnt;}
function transformed(tp,rows,mode){
 const L=tp.co[0].length,one=new Uint8Array(L);one[0]=1;
 const mul=(a,b)=>Uint8Array.from(one,(_,n)=>{let v=0;for(let j=0;j<=n;j++)v+=a[j]*b[n-j];return v&3;});
 const inv=a=>{const v=one.slice();for(let n=1;n<L;n++){let t=0;for(let j=1;j<=n;j++)t+=a[j]*v[n-j];v[n]=(-t)&3;}return v;};
 let h=one;if(mode==="recip"){const A=Uint8Array.from(one,(_,n)=>n===0||rows[0][n-1]==="+"?1:3);h=inv(mul(tp.co[0],A));}
 else if(typeof mode==="number")h=inv(tp.co[mode]);else if(mode==="D"||mode==="H"){for(let w=mode==="H"?2:1;w<=9;w++){const a=one.slice();a[w]=3;h=mul(h,a);}}
 return{co:tp.co.map(c=>mul(h,c)),target:h,mask:tp.mask};}

if(require.main===module){let [f,as,bs,ls]=process.argv.slice(2),a=Number(as||125),b=Number(bs||10205),L=Number(ls||48),r=JSON.parse(require("fs").readFileSync(f,"utf8"));console.log(JSON.stringify(search(a,b,L,tapes(r.rows,L)),null,2));}
module.exports={tapes,block,search,refSize,transformed};