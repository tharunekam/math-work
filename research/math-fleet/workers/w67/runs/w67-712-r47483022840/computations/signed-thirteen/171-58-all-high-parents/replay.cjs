function highRows(word,K,maxH,visit){
 const n=12,F=4095,link=Array.from({length:n},()=>Array(n).fill(0));let at=0,E=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(word[at++]==='1'){E++;for(let [i,j,k] of [[a,b,c],[b,c,a],[c,a,b]]){link[i][j]|=1<<k;link[i][k]|=1<<j;}}
 const dom=link.map((L,i)=>{let D=Array.from({length:7},()=>[]);function go(rem,row,d){D[d].push(row);if(d===6)throw Error('unexpected independent six');while(rem){let v=rem&-rem;rem^=v;go(rem&~L[31-Math.clz32(v)],row|v,d+1);}}go(F^(1<<i),0,0);return D;});
 const R=Array(n).fill(-1),hist=Array(maxH+1).fill(0);let nodes=0,sets=0;
 function legal(i,row){for(let a=0;a<n;a++)if(R[a]>=0&&(row>>a&1)&&(R[a]>>i&1))return false;return true;}
 function small(v,rem,loss,forkMax){nodes++;if(v===n){const h=220-E-forkMax+loss;if(h<0)throw Error('negative holes');if(h<=maxH){hist[h]++;visit(R.slice(),h);}return;}if(R[v]>=0){small(v+1,rem,loss,forkMax);return;}for(let d=4;d>=0;d--){const dd=6-d*(d-1)/2;if(dd>rem)continue;for(let m of dom[v][d])if(legal(v,m)){R[v]=m;small(v+1,rem-dd,loss+dd,forkMax);R[v]=-1;}}}
 function five(v,num){sets++;if(num>K)throw Error('too many simultaneous five-rows');let best=72+4*num,budget=maxH-(220-E-best);if(budget>=0)small(0,budget,0,best);
 for(let i=v;i<n;i++)for(let m of dom[i][5])if(legal(i,m)){R[i]=m;five(i+1,num+1);R[i]=-1;}}
 five(0,0);return {hist,nodes,sets};
}
function smallFixHoles(R,word,targetE,targetA,h,expectedH){
 const n=12,N=4096,F=N-1,pc=new Uint8Array(N);for(let m=1;m<N;m++)pc[m]=1+pc[m&(m-1)];
 const d=R.map(v=>pc[v]),A=d.reduce((p,x)=>p+x,0),ord=[],src=[];let at=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(word[at++]==='1'){let t=1<<a|1<<b|1<<c;ord.push(t);let s=0;for(let u of [a,b,c])if(R[u]&t)s|=1<<u;src.push(s);}
 const need=expectedH-h, rhs=66+ord.length-targetE-need, inc=new Uint8Array(N);if(need<0||need>2)throw Error('unexpected repair budget '+need);
 let stats=[0,0,0],witness=null;
 for(let I=0;I<N;I++){if(I){let bit=I&-I;inc[I]=inc[I^bit]+d[31-Math.clz32(bit)];}const k=targetA-A-pc[I];if(k<0||k>12-pc[I]||inc[I]+k*(k-1)/2!==rhs)continue;
 const free=F^I,bad=[];for(let j=0;j<ord.length;j++)if(!(I&src[j]))bad.push(ord[j]);stats[0]++;
 for(let O=free;;O=(O-1)&free){if(pc[O]===k){stats[1]++;let t=0,at=-1;for(let j=0;j<bad.length;j++)if(pc[bad[j]&O]<2){t=bad[j];at=j;break;}
 let success=!t;if(t&&need>=1){for(let v=t;v;v&=v-1){let pair=t^(v&-v), other=F;for(let j=at+1;j<bad.length;j++){let s=bad[j];if(pc[s&O]>=2||(s&pair)===pair)continue;if(need===1){other=0;break;}other&=s;if(pc[other]<2)break;}if(pc[other]>=2){success=true;break;}}}
 if(success){stats[2]++;if(!witness)witness=[I,O];}}if(!O)break;}}
 return {stats,witness};
}
const fs=require('node:fs'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const inputs=JSON.parse(zlib.gunzipSync(fs.readFileSync(require('node:path').join(__dirname,'all-high.json.gz'))));const expected=require('./receipt.json');
for(const e of [134,135,136]) {const words=inputs['s12e'+e];const hists=Array(13).fill(0),parents=Array(13).fill(0),T=Array.from({length:13},()=>[0,0,0]),p=[];let nodes=0,sets=0;
 for(let i=0;i<words.length;i++){const result=highRows(words[i],136-e,12,(R,h)=>{const r=smallFixHoles(R,words[i],171,58,h,12);if(r.witness)throw Error('restoration '+e+':'+i);for(let j=0;j<3;j++)T[h][j]+=r.stats[j];});nodes+=result.nodes;sets+=result.sets;for(let h=0;h<=12;h++){hists[h]+=result.hist[h];parents[h]+=Number(result.hist[h]>0);}if(result.hist.some(v=>v))p.push([i,result.hist.slice(10)]);}
 const got={e,parents,hists,T,nodes,sets,p};assert.deepEqual(got,expected[e-134]);console.log(e,hists.slice(10),T.slice(10));}
