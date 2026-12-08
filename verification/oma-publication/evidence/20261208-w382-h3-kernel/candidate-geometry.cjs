function exactE142Continuation(source, goal) {
 if (!Number.isInteger(goal) || !source.includes("≤ "+goal+") ||")) throw Error("source and goal differ");
 const pageLine=source.split("\n").find(s=>s.startsWith("private def page (i : Nat)"));
 const pages=Array.from(pageLine.matchAll(/0x[0-9a-f]+/g),m=>BigInt(m[0]));if(pages.length!==32)throw Error("missing 12-site pages");
 const tile=new Uint8Array(4096),independent=new Uint8Array(4096);let mismatches=0;
 for(let w=0;w<4096;w++){tile[w]=Number((pages[w>>>7]>>BigInt(12*(w&127)))&15n);
   let val=0;for(let d=1;3*d<12;d++){const ap=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(ap){const b=ap&-ap;val=Math.max(independent[w^b],independent[w^(b<<d)],independent[w^(b<<(2*d))],independent[w^(b<<(3*d))]);break;}}
   independent[w]=w?(val||independent[w&(w-1)]+1):0;if(independent[w]!==tile[w])mismatches++;
 }
 if(mismatches)throw Error("literal twelve-site capacity mismatch: "+mismatches);
 const line=source.match(/def layouts : List \(List Nat\) :=\n  (\[[^\n]+\])/);const layouts=JSON.parse(line[1]);if(!layouts.every(parts=>parts.reduce((a,b)=>a+b,0)===23))throw Error("bad partition");
 const table=new Uint8Array(1<<23),full22=(1<<22)-1,full23=(1<<23)-1;
 function cap(n){if(table[n])return table[n]-1;let b=n<1<<22?13:14;for(const parts of layouts){let sum=0,rest=n;
   for(const k of parts){sum+=tile[rest&((1<<k)-1)];rest>>>=k;}if(sum<b)b=sum;
 }table[n]=b+1;return b;}
 function compressEven(v){v&=0x55555555;v=(v|(v>>>1))&0x33333333;v=(v|(v>>>2))&0x0f0f0f0f;v=(v|(v>>>4))&0x00ff00ff;return(v|(v>>>8))&65535;}
 function packs(a,b){if(cap(a&full22)+cap(((a>>>22)|(b<<10))&full23)<=goal)return true;
 if(cap(a&full23)+cap(((a>>>23)|(b<<9))&full22)<=goal)return true;
 return cap(compressEven(a)|(compressEven(b)<<16))+cap(compressEven(a>>>1)|(compressEven(b>>>1)<<16))<=goal;}
 const blocked=Array.from({length:22},(_,j)=>{const i=j+45,res=[];for(let d=i-44;3*d<=i;d++){let l=0,h=0;for(let t=1;t<=3;t++){const k=i-t*d;if(k<32)l|=1<<k;else h|=1<<(k-32);}res.push([l,h]);}return res;});
 const rules=Array.from({length:90},(_,i)=>{let a=[];for(let d=1;2*d<=i&&i+d<90;d++){const j=i+d-45;a.push([i-d,i-2*d,j<32?~(1<<j):-1,j>=32?~(1<<(j-32)):-1]);}return a;});
 const active=new Uint8Array(90);
 return function judge(word){const left=word|0,high=Math.floor(word/2**32);for(let i=0;i<32;i++)active[i]=(left>>>i)&1;for(let i=32;i<45;i++)active[i]=(high>>>(i-32))&1;
 let lo=-1;for(let j=0;j<22;j++)for(const [a,b] of blocked[j])if((left&a)===a&&(high&b)===b){lo&=~(1<<j);break;}
 let states=0,depth=0;function visit(fuel,a,b,A,B){states++;depth=Math.max(depth,45-fuel);if(packs(a,b))return true;if(!fuel)return false;
 const low=a&~A,hi=b&~B;if(!(low||hi))return false;const j=low?31-Math.clz32(low&-low):63-Math.clz32(hi&-hi);
 const x=j<32?1<<j:0,y=j<32?0:1<<(j-32);if(!visit(fuel-1,a&~x,b&~y,A,B))return false;
 const i=j+45;let aa=a,bb=b;for(const [p,q,ml,mh] of rules[i])if(active[p]&&active[q]){aa&=ml;bb&=mh;}active[i]=1;const ok=visit(fuel-1,aa,bb,A|x,B|y);active[i]=0;return ok;
 }const ok=visit(45,lo,8191,0,0);return{ok,states,depth};};
}

function crossFilterWitness(k,fronts,tails,words) {
 function pack(n){let hex="";for(let i=n.length-1;i>=0;i--)hex+=n[i].toString(16).padStart(8,"0");return BigInt("0x"+(hex||"0"));}
 const width=22,N=tails.length,chunks=Math.ceil(N/32),raw=Array.from({length:23},()=>new Uint32Array(chunks));
 const ids=new Map();for(let i=0;i<N;i++){const w=tails[i];ids.set(w,i);let bits=w;while(bits){const q=bits&-bits,j=31-Math.clz32(q);raw[j][i>>>5]|=1<<(i&31);bits^=q;}}
 const all=(1n<<BigInt(N))-1n,cols=raw.map(pack),by=new Map();let geometries=0;for(let d=1;3*d<45;d++)for(let a=0;a<22&&a+3*d<45;a++){if(a+3*d<22)continue;geometries++;let lo=0,hi=0,bits=all,nwin=0;for(let t=0;t<4;t++){const j=a+t*d;if(j<22)lo|=1<<j;else{hi|=1<<(j-22);bits&=cols[j-22];nwin++;}}if(bits===0n)continue;
 const key=lo;let row=by.get(key);if(!row){row={lo,drop:0n,n:nwin};by.set(key,row);}row.drop|=bits;row.n=Math.min(row.n,nwin);}
 const rows=Array.from(by.values(),z=>({lo:z.lo,keep:all^z.drop,n:z.n})).sort((a,b)=>a.n-b.n);
 const expected=new Map();for(const word of words){const hi=Math.floor(word/2**width),id=ids.get(hi);if(id===undefined)continue;const lo=word%(2**width);let list=expected.get(lo);if(!list){list=[];expected.set(lo,list);}list.push(id);}
 let viable=0,count=0,triggered=0,equal=0;for(const f of fronts){let live=all;for(const r of rows){if((f&r.lo)===r.lo){live&=r.keep;triggered++;if(live===0n)break;}}let actual=0n;const list=expected.get(f);if(list){for(const id of list)actual|=1n<<BigInt(id);expected.delete(f);count+=list.length;}if(actual!==live)throw Error("packed 22/23 join failure in rank "+k+" at prefix "+f);equal++;if(live)viable++;}
 if(expected.size)throw Error("orphan physical prefix");return{suffix_rank:k,physical_prefixes:fronts.length,physical_suffixes:tails.length,possible_pairs:fronts.length*tails.length,cross_progressions:geometries,nonempty_trigger_families:rows.length,applied_bitmap_filters:triggered,prefixes_compared:equal,prefixes_with_survivors:viable,matched_boards:count};
}

function splitSubsets(n,lo,hi){const groups=Array.from({length:hi+1},()=>[]);function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}const cap=1<<n;for(let w=0;w<cap;w++){const k=pop(w);if(k<lo||k>hi)continue;let free=true;for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}if(free)groups[k].push(w);}return groups;}

module.exports = {exactE142Continuation, crossFilterWitness, splitSubsets};
