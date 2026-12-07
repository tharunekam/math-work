function h8ZeroTriple(caseList){
 const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;},labels=[0,1,2,3,4,5,6,7],p=[];
 for(let a=0;a<8;a++)for(let b=0;b<a;b++)p.push((1<<a)|(1<<b));
 const FC=[66,67,68,69,70,68,69,68,67];
 const results=[];
 for(const [s,A,B]of caseList){
 const specials=s===2?[A]:[A,B],caps=labels.map(l=>3-specials.filter(v=>v>>l&1).length),kMin=(s===2?12:13)-specials.reduce((x,v)=>x+pop(v),0),maxK=13-specials.length,edge=[],out=[],stats={partial:0,raw:0,exact:0,failedForced:0};
 const pairIndex=new Map(p.map((m,i)=>[m,i])),aut=[];
 function perms(t,left,sw){if(!left.length){const g=p.map(m=>{let z=0;for(const i of labels)if(m>>i&1)z|=1<<t[i];return pairIndex.get(z);});aut.push(g);return;}
 const i=t.length;for(const v of left){if((A>>i&1)!==((sw?B:A)>>v&1))continue;if(s===1&&(B>>i&1)!==((sw?A:B)>>v&1))continue;perms(t.concat(v),left.filter(w=>w!==v),sw);}
 }perms([],labels,false);if(s===1&&A!==B&&pop(A)===pop(B))perms([],labels,true);
 const allowed=p.map(m=>specials.every(x=>pop(x&~m)<=3&&5-s-2*pop(x&m)>=0));
 function validTriple(a,b,c,slack){const req=68+slack-FC[8-pop(a|b|c)],inH=!!(a&b&c);if(req>1||inH&&req> -1)return false;
 if(req===1&&(18+2*slack+pop(a&b)+pop(a&c)+pop(b&c)>23))return false;return true;}
 const regularValid=[];for(let i=0;i<p.length;i++){regularValid[i]=[];for(let j=0;j<p.length;j++){
 regularValid[i][j]=specials.every(S=>validTriple(p[i],p[j],S,s));
 }}
 function validCanon(E){const len=E.length;for(const act of aut){const image=E.map(i=>act[i]).sort((a,b)=>a-b);for(let j=0;j<len;j++){if(image[j]<E[j])return false;if(image[j]>E[j])break;}}return true;}
 function check(){const k=edge.length,extra=13-specials.length-k-caps.reduce((a,b)=>a+b,0);if(extra<0)return;stats.raw++;
 const S=[...specials,...edge.map(e=>p[e]),...caps.flatMap((n,l)=>Array(n).fill(1<<l)),...Array(extra).fill(0)],M=specials.length+k,D=specials.length;
 const H=labels.map(l=>S.reduce((m,t,i)=>m|((t>>l&1)<<i),0));if(new Set(H).size!==8)return;
 const forced=new Set(),forbidden=new Set(H);
 for(let i=D;i<M;i++)for(let j=i+1;j<M;j++)for(let v=0;v<13;v++)if(i!==v&&j!==v){
 const mark=v<D?s:0;if(!validTriple(S[i],S[j],S[v],mark))return;
 const t=1<<i|1<<j|1<<v;if(68+mark-FC[8-pop(S[i]|S[j]|S[v])]===1)forced.add(t);
 if(18+2*mark+pop(S[i]&S[j])+pop(S[i]&S[v])+pop(S[j]&S[v])>23)forbidden.add(t);
 }stats.exact++;
 for(const t of forced){if(forbidden.has(t)){stats.failedForced++;return;}
 for(let x=0;x<13;x++)if(!(t>>x&1)){let good=true;for(let bit=t;bit;bit&=bit-1)if(!forced.has((t^(bit&-bit))|1<<x))good=false;if(good){stats.failedForced++;return;}}
 }
 out.push({s,A,B,signatures:S,holes:H,forced:[...forced],forbidden:[...forbidden]});
 }
 function go(start){stats.partial++;if(edge.length>=kMin)check();
 if(edge.length>=maxK||edge.length+Math.floor(caps.reduce((a,b)=>a+b,0)/2)<kMin)return;
 for(let i=start;i<p.length;i++){if(!allowed[i])continue;const m=p[i],u=31-Math.clz32(m&-m),v=31-Math.clz32(m^(1<<u));if(caps[u]===0||caps[v]===0)continue;
 if(edge.some(e=>!regularValid[e][i]))continue;let bad=false;for(let j=0;j<edge.length&&!bad;j++)for(let l=0;l<j;l++)if(!validTriple(p[edge[j]],p[edge[l]],m,0)){bad=true;break;}if(bad)continue;
 edge.push(i);if(validCanon(edge)){caps[u]--;caps[v]--;go(i);caps[u]++;caps[v]++;}edge.pop();
 }}
 go(0);results.push({s,A,B,stats,out});
 }
 return results;
}
function specialPatterns(){const a=[];for(let h=0;h<=4;h++)a.push([2,(1<<h)-1,0]);for(let h=0;h<=5;h++)for(let g=h;g<=5;g++)for(let j=0;j<=h;j++)if(h+g-j<=8)a.push([1,(1<<h)-1,(1<<j)-1|(((1<<(g-j))-1)<<h)]);return a;}
module.exports={h8ZeroTriple,specialPatterns};
