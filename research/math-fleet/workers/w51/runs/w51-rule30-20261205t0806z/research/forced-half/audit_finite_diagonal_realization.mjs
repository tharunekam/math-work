function advance(g,input){return (g&1)*2+(input^Number(!!g))}
function left(b,i){return i===0?2+b:i===1?1:0}
function right(b,i){return i===0?(1-b)*2+b:i===1?2+b:i===2?1:0}
function dispatch(s,b){return s.map(g=>{let v=advance(g,b);b=g&1;return v})}
function physical(k,s,xs){let L=xs.length,R=k+L;
const w=s.slice().reverse().map(g=>g>>1),edges=s.slice().reverse().map(g=>g&1);
let row=Array.from({length:R+k+2},(_,i)=>xs[i]??0);
for(let t=k-1;t>=0;t--){let a=w[t],b=edges[t];row=row.map(y=>{let next=y^(a|b);a=b;b=next;return a})}
row=row.map((v,i)=>i<R?v:0);let rows=[row];for(let t=0;t<k;t++){let ext=Array(row.length).fill(0);for(let j=0;j<ext.length;j++)ext[j]=(row[j+1]??0)^(row[j]|(j?row[j-1]:w[t]));row=ext;rows.push(ext)}
if(xs.some((bit,j)=>row[j]!==bit)||edges.some((bit,t)=>bit!==rows[t][0]))throw Error("cone realization did not preserve history and word");
const stack=j=>Array.from({length:k},(_,i)=>{let t=k-1-i;return 2*(j?rows[t][j-1]:w[t])+rows[t][j]});
if(stack(0).join()!==s.join())throw Error("wrong initial tower");
return stack(L)}
const records=[];for(const k of [1,2,3,4,5,6,7,8,9,10,16,32,64]){const N=k<=10?2**(k-1):64,b=k%2,A=Array.from({length:k},(_,i)=>left(b,i)),B=Array.from({length:k},(_,i)=>right(b,i));
for(let w=0;w<N;w++){let word=Array.from({length:k-1},(_,j)=>k<=10?(w>>j&1):((w+1)*2654435761>>>((j*7)%31))&1),a=physical(k,A,word),b=physical(k,B,word);
if(a.join()===b.join()||[0,1].some(v=>dispatch(a,v).join()!==dispatch(b,v).join()))throw Error("incorrect sharp physical endpoint")}
records.push({k,terminal_words:N,verified_finite_rows:2*N})}
console.log(JSON.stringify({records,finite_halves:records.reduce((v,c)=>v+c.verified_finite_rows,0)},null,2));
