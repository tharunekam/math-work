const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
function oneHoleRegular(row,word){
 const n=11,N=2048,F=N-1,pc=new Uint8Array(N);for(let i=1;i<N;i++)pc[i]=1+pc[i&(i-1)];const degree=row.map(x=>pc[x]),s=Array(n).fill(0),ingo=Array(n).fill(0),ordinary=[],holes=[];let at=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(row[i]>>j&1)ingo[j]|=1<<i;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
  const tri=1<<i|1<<j|1<<k,source=[i,j,k].reduce((w,a)=>w+((row[a]&tri)?1<<a:0),0),fork=[i,j,k].some(a=>pc[row[a]&tri]===2);
  const e=word[at++]==='1';if(fork&&e)throw Error('invalid old word');const h=!e&&!fork;if(e)ordinary.push([tri,source]);if(h)holes.push(tri);
  for(let a of [i,j,k])s[a]+=e?1:h?-1:0;
 }if(ordinary.length!==100||holes.length!==7)throw Error('unverified old stratum');const stats=[0,0,0],out=[];
 let threes=0,fours=0;for(let i=0;i<n;i++){if(degree[i]===3)threes|=1<<i;else if(degree[i]===4)fours|=1<<i;}
 if(pc[threes]!==4||pc[fours]!==6||degree.filter(d=>d===5).length!==1)throw Error('old histogram');
 for(let dy of [4,5]){const choices=dy===5?[0]:degree.flatMap((d,i)=>d===4?[1<<i]:[]);
 for(let t of choices){const I=threes|t,free=F^I;
  for(let O=free;;O=(O-1)&free){if(pc[O]===dy){stats[0]++;let P=0,ok=true;
   for(let i=0;i<n;i++){const need=s[i]+10-pc[ingo[i]&I]-(I>>i&1?degree[i]:0)-(O>>i&1?dy-1:0)-31;
    if(need===2)P|=1<<i;else if(need!==0){ok=false;break;}}
   if(ok&&pc[P]===2&&(O&P)!==P){let a=P&-P,b=P^a,ia=31-Math.clz32(a),ib=31-Math.clz32(b);if(!((I&a)&&(row[ia]&b)||(I&b)&&(row[ib]&a))){stats[1]++;if(ordinary.every(([T,src])=>pc[O&T]>=2||(I&src)||(P&T)===P)){
    stats[2]++;out.push({R:row.map((r,i)=>r+(I>>i&1?1<<n:0)).concat(O),H:holes.concat(P|1<<n)});}}}}
    if(!O)break;}
 }}return {stats,out};
}
function secondMarked(R,word){
 const n=11,degree=[],E=[],oldS=Array(n).fill(0),F=2047;const pc=t=>{let a=0;while(t){t&=t-1;a++;}return a;};for(let r of R)degree.push(pc(r));
 const sets=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)sets.push([i,j,k]);
 for(const [at,vs] of sets.entries()){const t=vs.reduce((q,a)=>q|1<<a,0);let s=word[at]==='1'?1:vs.some(a=>pc(R[a]&t)===2)?0:-1;for(let a of vs)oldS[a]+=s;if(s===1)E.push(t);}
 const ret=[0,0,0];const masks=[...Array(2048)].map((_,i)=>i).filter(i=>pc(i)===2);let all3=0;for(let i=0;i<n;i++)if(degree[i]===3)all3|=1<<i;
 for(const B of masks){if(B&all3)continue;for(const c of [-1,...Array(11).keys()]){if(c>=0&&(degree[c]!==4||(B>>c&1)))continue;
  const I=all3|(c<0?0:1<<c);const O=F&~(B|I);ret[0]++;const okLink=Array(n).fill(0);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const f=(O>>i&1)&&(O>>j&1)||(I>>i&1)&&(R[i]>>j&1)||(I>>j&1)&&(R[j]>>i&1);
   if(!f){okLink[i]|=1<<j;okLink[j]|=1<<i;}
  }
  let possible=F;
  for(const a of E){let u=a&-a,v=(a^u)&-(a^u),w=a^u^v,i=31-Math.clz32(u),j=31-Math.clz32(v);if((okLink[i]&(v|w))===(v|w)&&(okLink[j]&w)){possible&=a;if((possible&(possible-1))===0)break;}}
  if((possible&(possible-1))===0)continue;
  for(let p of masks){if((p&possible)!==p)continue;const u=p&-p,i=31-Math.clz32(u);if(!(okLink[i]&(p^u)))continue;
   ret[1]++;if(oldS.every((s,a)=>s+pc(okLink[a])-2*(p>>a&1)===31))ret[2]++;
  }
 }}return ret;
}
const words=fs.readFileSync(path.join(__dirname,'100-H7.txt'),'utf8').trim().split(/\s+/),manifest=read('manifest.json'),expected=read('receipt.json');
const pop=q=>{let n=0;while(q){q&=q-1;n++;}return n;};let count=0,matches=0,first=[0,0,0],second=[0,0,0];
for(const [s,p]of manifest.parts.entries()){
 const entries=read('raw/'+s+'.json');let shardRows=0,shardMatches=0;
 for(const c of entries){assert.equal(c.word,words[c.index]);for(const R of c.rows){shardRows++;
 if(R.map(pop).sort((a,b)=>a-b).join()!=='3,3,3,3,4,4,4,4,4,4,5')continue;shardMatches++;
 const a=oneHoleRegular(R,c.word).stats,b=secondMarked(R,c.word);for(let j=0;j<3;j++){first[j]+=a[j];second[j]+=b[j];}assert.equal(a[0],b[0]);assert.equal(a[2],b[2]);}}
 assert.equal(p.rows,shardRows);assert.equal(shardMatches,expected.shardMatches[s]);matches+=shardMatches;count+=shardRows;}
const actual={parents:words.length,count,matches,first,second,shardMatches:expected.shardMatches};assert.deepEqual(actual,expected);console.log(JSON.stringify(actual));