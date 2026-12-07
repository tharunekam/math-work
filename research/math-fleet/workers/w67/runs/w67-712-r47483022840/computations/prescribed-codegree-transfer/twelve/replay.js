"use strict";
function verify(raw,ws,ten){
 const values=[132,133,134,135,136,136,136,136,135,133,130],old=[99,100,101,102,102,102,102,102,101,99],one=[];
 function table(n){const pairs=[],tri=[],quads=[],m=(a,b,c)=>(1<<a)|(1<<b)|(1<<c);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push((1<<a)|(1<<b));for(let c=b+1;c<n;c++){tri.push(m(a,b,c));for(let d=c+1;d<n;d++)quads.push([m(a,b,c),m(a,b,d),m(a,c,d),m(b,c,d)]);}}return {pairs,tri,quads};}
 const t=table(12);function scan(F){const f=new Set(F);if(f.size!==F.length)throw Error("duplicated triple");for(const q of t.quads)if(q.every(s=>f.has(s)))throw Error("ordinary tetrahedron");return t.pairs.map(p=>F.filter(m=>(m&p)===p).length);}
 for(let c=0;c<=10;c++){let w=ws[c];if(w.length!==values[c]||w.some(x=>!t.tri.includes(x))||scan(w)[0]!==c)throw Error("marked witness");}
 const hens={},lengths={s12e134:4881,s12e135:89,s12e136:4,s12e137:0};
 for(const [key,length] of Object.entries(lengths)){const words=raw[key],e=+key.slice(4),hist=Array(11).fill(0);if(words.length!==length)throw Error("ordinary source count");for(const w of words){const F=t.tri.filter((_,i)=>w[i]==="1");if(F.length!==e||w.length!==220)throw Error("bad incidence string");for(const d of scan(F))hist[d]++;}hens[e]={types:length,pairs:length*66,checkedFourSets:length*495,histogram:hist};}
 if(hens[134].histogram[9]||hens[135].histogram[9]||hens[136].histogram[9]||!hens[135].histogram[8]||hens[136].histogram[8])throw Error("marked high-pair catalogue");
 const lt=table(10),pc=m=>{let r=0;for(;m;m&=m-1)r++;return r},sizes=new Uint8Array(1024);for(let m=1;m<1024;m++)sizes[m]=1+sizes[m&(m-1)];
 const alpha={};
 for(const e of [74,75]){const words=ten["E"+e],hist={};for(const w of words){const F=lt.tri.filter((_,i)=>w[i]==="1");if(F.length!==e)throw Error("ten edge total");for(let i=0;i<10;i++){const link=F.filter(t=>t>>i&1).map(t=>t^(1<<i));let best=0;for(let X=0;X<1024;X++)if(!(X>>i&1)&&sizes[X]>best&&link.every(q=>(q&X)!==q))best=sizes[X];hist[best]=(hist[best]||0)+1;}}
 alpha[e]=hist;if(Math.max(...Object.keys(hist).map(Number))!==(e===74?5:4))throw Error("link independence");}
 for(let c=0;c<=10;c++){const num=204+c*(old[c-1]||0)+(10-c)*(old[c]||0);
 one.push(Math.min(136,Math.floor(num/9)));}
 return {order:12,distinguishedPair:[0,1],maxima:values,genericDeletionUpper:one,ordinary:hens,oldLinkIndependence:alpha,oneOutsider:{codegree:9,oldOrdinaryUpper:75,oldCoreWithoutOutsiderUpper:54,oneRootCapacity:54,required:134,losses:Array.from({length:5},(_,l)=>({loss:l,requiredOldEdges:71+l,minimumOutsiderDegree:17+l,maximumOutsiderDegree:36-(9-l)*(8-l)/2,minimumLinkIndependence:9-l}))},witnesses:values.map((e,c)=>({c,e,checkedFourSets:t.quads.length}))};
}
if(typeof module!=="undefined"&&require.main===module){const fs=require("node:fs"),z=require("node:zlib"),[a,b,c]=process.argv.slice(2);const raw=JSON.parse(z.gunzipSync(fs.readFileSync(a)));console.log(JSON.stringify(verify(raw,JSON.parse(fs.readFileSync(b,"utf8")),JSON.parse(fs.readFileSync(c,"utf8"))),null,2));}
