function sig(s,k){let out="";for(;k;k--){out+=(s&1)?2:((s>>1)&1);let c=s&1,x=s>>2,u=0;for(let j=0;j<k-1;j++){let g=x>>(2*j)&3;u|=((g&1)*2+(c^+!!g))<<(2*j);c=g&1}s=u}return out}
function history(w,b,k){let s=0;for(let t=0;t<k;t++)s+=(((w>>t&1)*2)+(b>>t&1))*4**(k-1-t);return s}
function update(s,k,y){let out=0;for(let i=0;i<k;i++){let g=s>>(2*i)&3;out|=((g&1)*2+(y^Number(!!g)))<<(2*i);y=g&1}return out}
const pairs=[],words=4096;for(let w=0;w<8;w++){const low=w&1?0:w&2?1:6,high=w&1?1:w&2?2:7;
const A=history(w,low,3),B=history(w,high,3);if(!((low^high)&1)||sig(A,3)!==sig(B,3))throw Error("not a twin");
for(let y=0;y<words;y++){let a=A,b=B;for(let j=0;j<12;j++){a=update(a,3,(y>>j)&1);b=update(b,3,(y>>j)&1);if(j>=2&&a!==b)throw Error("physical tail discrepancy")}}
pairs.push({wall:w,first:low,second:high,phase:sig(A,3)})}
let low=Array.from({length:4},(_,b)=>sig(history(0,b,2),2));if(new Set(low).size!==4)throw Error("incorrect two-tick lower bound");
console.log(JSON.stringify({three_tick_walls:pairs,terminal_words_per_wall:words,full_terminal_traces:words*8,two_tick_white_wall_classes:low},null,2));
