"use strict";
function test(n,words,thresholds){
 const pc=new Uint8Array(1<<n);for(let i=1;i<pc.length;i++)pc[i]=1+pc[i&(i-1)];const comb=m=>pc[m]*(pc[m]-1)/2,full=pc.length-1,tris=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)tris.push([a,b,c]);
 let nodes=0,domains=0;const accepted=thresholds.map(()=>0),first=thresholds.map(()=>null);
 for(const [index,word] of words.entries()){
 const G=Array.from({length:n},(_,v)=>Array.from({length:n},(_,i)=>full&~(1<<v)&~(1<<i)));let E=0;
 if(word.length!==tris.length)throw Error("word size");
 tris.forEach(([a,b,c],i)=>{if(word[i]==="1"){E++;G[a][b]&=~(1<<c);G[a][c]&=~(1<<b);G[b][a]&=~(1<<c);G[b][c]&=~(1<<a);G[c][a]&=~(1<<b);G[c][b]&=~(1<<a);}});
 const rows=G.map((g,v)=>{let found=[];function bk(s,p,x){if(!(p|x)){found.push(s);return;}const union=p|x;let best=-1,w=0;for(let q=union;q;q&=q-1){const i=31-Math.clz32(q&-q),w0=pc[p&g[i]];if(w0>best){best=w0;w=i;}}for(let q=p&~g[w];q;q&=q-1){const bit=q&-q,i=31-Math.clz32(bit);bk(s|bit,p&g[i],x&g[i]);p^=bit;x|=bit;}}bk(0,full^(1<<v),0);domains+=found.length;return found;});
 for(let t=0;t<thresholds.length;t++){const want=tris.length-E-thresholds[t],available=rows.map((_,v)=>full^(1<<v));
 function select(){nodes++;const best=[],value=[];let total=0;for(let i=0;i<n;i++){let max=-1,mask=0;for(let r of rows[i]){const m=r&available[i],s=comb(m);if(s>max){max=s;mask=m;}}value[i]=max;best[i]=mask;total+=max;}if(total<want)return false;
 let x=-1,y=-1,top=-1;for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(((best[i]>>j)&1)&&((best[j]>>i)&1)){const score=value[i]+value[j];if(score>top){top=score;x=i;y=j;}}if(x<0)return best;
 available[x]^=1<<y;let result=select();available[x]^=1<<y;if(result)return result;
 available[y]^=1<<x;result=select();available[y]^=1<<x;return result;}
 const found=select();if(found){accepted[t]++;if(!first[t])first[t]={index,E,rows:found,holes:tris.length-E-found.reduce((s,r)=>s+comb(r),0)};}}
 }return {n,classes:words.length,thresholds,accepted,first,nodes,domains};
}
if(typeof module!=="undefined"&&require.main===module){const [n,file,...h]=process.argv.slice(2);console.log(JSON.stringify(test(+n,require("node:fs").readFileSync(file,"utf8").trim().split(/\r?\n/),h.map(Number))));}
