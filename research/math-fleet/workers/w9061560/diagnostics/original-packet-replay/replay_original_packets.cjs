"use strict";
const N=218, board=(1n<<218n)-1n;
const mask=(n)=>(1n<<BigInt(n))-1n;
const at=(n)=>1n<<BigInt(n);

function bitFunction(lean,name,args){
  const marker="def "+name+" ";
  const start=lean.indexOf(marker);
  if(start<0 || lean.indexOf(marker,start+1)>=0) throw Error("Missing or duplicate "+name);
  const tail=lean.slice(start).split("\n").slice(1);
  let end=tail.findIndex(l=>/^(?:def |lemma |theorem |private |\/-)/.test(l));
  if(end<0) throw Error("Missing end "+name);
  const body=tail.slice(0,end).join("\n").trim().split(/\n  (?=let [A-Za-z_]\w* := |Nat\.)/);
  const allowed=new Set(args),cmd=[];
  const ops={"Nat.land":2,"Nat.lor":2,"shR1":3,"shL1":3};
  function trans(expr){
    const t=expr.match(/(?:Nat\.(?:land|lor)|[A-Za-z_]\w*|\d+|[()*])/g)||[];
    if(t.join("")!==expr.replace(/\s/g,"")) throw Error("Unhandled token in "+expr);
    let i=0;
    function term(){
      const v=t[i++];
      if(v==="("){const x=term();if(t[i++]!==")")throw Error("Incorrect parenthesis");return x;}
      if(v in ops){
        const z=Array.from({length:ops[v]},term);
        if(v==="Nat.land")return "("+z[0]+"&"+z[1]+")";
        if(v==="Nat.lor")return "("+z[0]+"|"+z[1]+")";
        return "(("+z[2]+(v==="shR1"?">>":"<<")+z[1]+")&"+z[0]+")";
      }
      if(/^\d+$/.test(v))return v+"n";
      if(!allowed.has(v))throw Error("Unknown symbol "+v);
      return v;
    }
    let res=term();while(t[i]==="*"){i++;res="("+res+"*"+term()+")";}
    if(i!==t.length)throw Error("Independent parse failed "+expr);
    return res;
  }
  for(const raw of body){
    const m=/^let (\w+) := ([\s\S]+)$/.exec(raw);
    if(m){const exp=trans(m[2]);if(allowed.has(m[1]))throw Error("Duplicate symbol");cmd.push("const "+m[1]+"="+exp+";");allowed.add(m[1]);}
    else cmd.push("return "+trans(raw)+";");
  }
  return Function(...args, cmd.join("\n"));
}

function witnessPackets(lean){
  const packets=[], roots=[];
  const seedPattern=/private theorem closed(\d+) : ClosedState 218 \(red\1, blue\1\) :=\n([\s\S]*?)(?=\n\nprivate theorem goal\1\b)/g;
  for(const seed of lean.matchAll(seedPattern)){
    const number=Number(seed[1]),expr=seed[2];
    const fixed=(str)=>BigInt(new RegExp("^def "+str+number+" : Nat := (0x[0-9a-f]+)$","m").exec(lean)[1]);
    const token=/\s*(?:\(br (\d+)|\(chunk (\d+) (0x[0-9a-f]+)\)|(\)))/y;
    let i=0;
    function readToken(){token.lastIndex=i;const m=token.exec(expr);if(!m)throw Error("Malformed proof at "+i);i=token.lastIndex;return m;}
    function outer(r,b){
      const t=readToken();
      if(t[2]){
        const root=roots.length,start=packets.length;
        const suffix=packet(Number(t[2]),BigInt(t[3]),r,b,root,number);
        if(suffix!==0n)throw Error("Unconsumed packet suffix");
        roots.push({seed:number,start,end:packets.length});
      }else{
        if(!t[1])throw Error("Expected branch");
        const p=Number(t[1]);if(p>=N)throw Error("Branch beyond board");
        outer(r|at(p),b);outer(r,b|at(p));
        if(!readToken()[4])throw Error("Missing parenthesis");
      }
    }
    function packet(fuel,tape,r,b,root,s){
      if(fuel===0)throw Error("Insufficient packet fuel");
      if(tape&1n){const p=(tape>>1n)&255n;if(p>=218n)throw Error("Packet branch beyond board");
        const later=packet(fuel-1,tape>>9n,r|at(p),b,root,s);return packet(fuel-1,later,r,b|at(p),root,s);
      }
      const g=Number((tape>>1n)&7n),h=Number((tape>>4n)&31n),width=Number((tape>>9n)&2047n);
      const data=tape>>20n,code=data&mask(width),states=[];
      function collect(level,sub,red,blue){
        if(level===0){states.push([red,blue]);return sub;}
        if(!(sub&1n)){states.push([red,blue]);return sub>>1n;}
        const p=Number((sub>>1n)&255n);if(p>=N)throw Error("Collector branch beyond board");
        const rest=collect(level-1,sub>>9n,red|at(p),blue);return collect(level-1,rest,red,blue|at(p));
      }
      const tail=collect(h+1,code,r,b);
      if(states.length>2**g||tail!==0n)throw Error("Incorrect collected size or suffix");
      packets.push({root,seed:s,g,h,width,states});return data>>BigInt(width);
    }
    outer(fixed("red"),fixed("blue"));
    if(expr.slice(i).trim())throw Error("Unused outer term");
  }
  if(!roots.length)throw Error("No source root");
  return{packets,roots};
}

function core(lean){
  const f3=bitFunction(lean,"force3",["M","d","r"]),f15=bitFunction(lean,"force15",["M","d","b"]),two=bitFunction(lean,"two15At",["M","u","b","d"]);
  function explicit(k,d,r,b){
    let red=0n,blue=0n,choice=0n;
    for(let i=0;i+(k-1)*d<N;i++){
      let missing=0n,unknown=0n,n=0,u=0;
      for(let j=0;j<k;j++){
        const bit=at(i+j*d),same=k===3?r:b;
        if(!(bit&same)){n++;missing|=bit;if(!(bit&(r|b))){u++;unknown|=bit;}}
      }
      if(n===0){for(let j=0;j<k;j++)missing|=at(i+j*d);}
      if(n<=1){if(k===3)blue|=missing;else red|=missing;}
      if(k===15&&n===2&&u===2)choice|=unknown;
    }
    return [blue,red,choice];
  }
  function compare(r,b){
    for(let d=1;d<=108;d++){
      const [blue]=explicit(3,d,r,b);
      if(f3(board,BigInt(d),r)!==blue)throw Error("Unexpected three-term forcing");
      if(d<=15){const [,red,choice]=explicit(15,d,r,b);if(f15(board,BigInt(d),b)!==red||two(board,board&~(r|b),b,BigInt(d))!==choice)throw Error("Unexpected 15-term forcing, d="+d);}
    }
  }
  function step(r,b){
    let newBlue=b;for(let d=1n;d<=108n;d++)newBlue|=f3(board,d,r);
    let newRed=r;for(let d=1n;d<=15n;d++)newRed|=f15(board,d,newBlue);
    return [newRed&board,newBlue&board];
  }
  function choose(r,b){
    const u=board&~(r|b);let pool=0n;
    for(let d=1n;d<=15n;d++)pool|=two(board,u,b,d);
    const x=pool||u;return x&-x;
  }
  function prove(red,blue,stats,depth=0){
    if(red&blue){stats.clashes[depth]++;return true;}
    const rounds=[4,2,2,2,2,2,7][depth];
    for(let j=0;j<rounds;j++){const [r,b]=step(red,blue);stats.rounds++;if(r&b){stats.clashes[depth]++;return true;}if(r===red&&b===blue)break;red=r;blue=b;}
    if(depth===6)return false;
    const bit=choose(red,blue);stats.splits[depth]++;
    return prove(red|bit,blue,stats,depth+1)&&prove(red,blue|bit,stats,depth+1);
  }
  return{prove,compare};
}
function checksum(seed){
  let state=BigInt(seed),bits=0n;
  for(let i=0;i<4;i++){state=(state*6364136223846793005n+1442695040888963407n)&mask(64);bits=(bits<<64n)|state;}
  return bits&board;
}
function run(lean,start,end,semantics){
  const {packets,roots}=witnessPackets(lean),{prove,compare}=core(lean);
  if(semantics){
    compare(0n,0n);compare(board,0n);compare(0n,board);
    for(let i=1;i<=8;i++){const x=checksum(i),y=checksum(i+23);compare(x,y&~x);compare(x&y,board^y);compare(checksum(i+37)&x,board^(x&y));}
  }
  const from=Math.max(start,0),to=Math.min(end,packets.length),stats={from,to,roots:roots.length,totalPackets:packets.length,states:0,rounds:0,splits:Array(6).fill(0),clashes:Array(7).fill(0)};
  for(let i=from;i<to;i++){for(const [r,b]of packets[i].states){if(!prove(r,b,stats))throw Error("Surviving original state in packet "+i);stats.states++;}}
  return stats;
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("node:fs"),crypto=require("node:crypto"),raw=fs.readFileSync(process.argv[2]);
  const first=Number(process.argv[3]||0),last=Number(process.argv[4]||Infinity);
  if(!Number.isSafeInteger(first)||first<0||!(Number.isSafeInteger(last)||last===Infinity)||last<=first)throw Error("Invalid half-open range");
  const input={git_blob:crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex"),sha256:crypto.createHash("sha256").update(raw).digest("hex"),bytes:raw.length};
  const result=run(raw.toString("utf8"),first,last,process.argv.includes("--geometry"));
  if(result.from>=result.to)throw Error("No source packets in selected range");
  console.log(JSON.stringify({input,result}));
}
if(typeof module!=="undefined")module.exports={run,witnessPackets,core};
