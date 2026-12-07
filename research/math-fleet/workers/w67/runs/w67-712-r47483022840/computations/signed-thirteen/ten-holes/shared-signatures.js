"use strict";
function sharedSignature(words){
 const triples=[];for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)for(let k=j+1;k<11;k++)triples.push([i,j,k,(1<<i)|(1<<j)|(1<<k)]);
 const st={parents:0,directions:0,atMost26:0,one:0,two:0},one=[],two=[],profiles={};
 for(const {index,word,rows}of words){st.parents++;const oe=Array(11).fill(0),abs=[];for(let z=0;z<165;z++){const t=triples[z];if(word[z]==="0"){abs.push(t);continue;}for(let j=0;j<3;j++)oe[t[j]]++;}
 for(const R of rows){st.directions++;const H=[],r=oe.slice();for(const [a,b,c,t]of abs){if((R[a]&(t^(1<<a)))===(t^(1<<a))||(R[b]&(t^(1<<b)))===(t^(1<<b))||(R[c]&(t^(1<<c)))===(t^(1<<c)))continue;H.push(t);r[a]--;r[b]--;r[c]--;}
 if(H.length!==7)throw Error("H7 parent mismatch");if(Math.max(...r)>26)continue;st.atMost26++;
 if(Math.min(...r)<22)continue;const elig=new Set();for(let a=0;a<11;a++)for(let b=0;b<=a;b++){let m=0,p=0,good=true;for(let i=0;i<11;i++){const w=r[i]-25+Number(i===a)+Number(i===b);if(w< -1||w>1){good=false;break;}if(w===-1)m++;if(w===1)p++;}if(good&&(m===1||m===2)&&p===6+m)elig.add(m);}
 if(elig.has(1)){st.one++;one.push({index,R,H});}if(elig.has(2)){st.two++;two.push({index,R,H});}const k=r.slice().sort((a,b)=>a-b).join(",");profiles[k]=(profiles[k]||0)+1;
 }}return {st,one,two,profiles};
}
module.exports={sharedSignature};
