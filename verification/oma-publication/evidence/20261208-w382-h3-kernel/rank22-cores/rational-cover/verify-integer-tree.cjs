"use strict";

// Verify a packed rational-cover tree without loading simplex, branching heuristics or generated row lists.
function verifyPacked(word, certificate, capacities, target, maximumWindow, rank=23) {
  const left=new Set();
  for(let i=0;i<45;i++) if(Math.floor(word / 2**i)%2===1) left.add(i);
  if(!Number.isSafeInteger(word)||word<0||word>=2**45||left.size!==rank)throw Error("invalid left word");
  const allAP=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)allAP.push([a,a+d,a+2*d,a+3*d]);
  if(allAP.some(row=>row.every(x=>left.has(x))))throw Error("left half contains a progression");
  const stats={nodes:0,leaves:0,depth:0,rows:0,largestWindow:0};
  function require(ok,message){if(!ok)throw Error(message);}
  function visit(node,positive,negative,depth) {
    require(Array.isArray(node),"invalid decision node");
    stats.nodes++;stats.depth=Math.max(stats.depth,depth);
    if(node[0]===1) {
      const [,point,no,yes]=node;
      require(node.length===4&&Number.isInteger(point)&&point>=0&&point<45,"invalid pivot");
      const x=45+point;
      require(!positive.has(x)&&!negative.has(x),"repeated pivot");
      negative.add(x);visit(no,positive,negative,depth+1);negative.delete(x);
      positive.add(x);visit(yes,positive,negative,depth+1);positive.delete(x);
      return;
    }
    stats.leaves++;
    if(node[0]===2) {
      const [,a,d,n]=node;
      require(node.length===4&&[a,d,n].every(Number.isInteger)&&a>=0&&d>0&&n>0&&n<=maximumWindow&&a+(n-1)*d<90,"invalid conflicting window");
      let occupied=0;for(let j=0;j<n;j++)occupied+=Number(positive.has(a+j*d));
      require(occupied>capacities[n],"conflict is not certified");
      stats.largestWindow=Math.max(stats.largestWindow,n);
      return;
    }
    require(node[0]===0&&node.length===3,"invalid weight leaf");
    const [,expected,cert]=node;
    require(Number.isSafeInteger(expected)&&expected>=0&&Array.isArray(cert),"invalid cover numerator");
    const blocked=new Set(negative);
    for(const row of allAP){
      const unknown=row.filter(x=>!positive.has(x));
      if(unknown.length===0)throw Error("use a conflict terminal for a complete AP");
      if(unknown.length===1&&unknown[0]>=45)blocked.add(unknown[0]);
    }
    const live=new Set(Array.from({length:45},(_,i)=>45+i).filter(x=>!positive.has(x)&&!blocked.has(x)));
    const coefficients=new Uint32Array(90);
    let numerator=0;
    for(const row of cert) {
      require(Array.isArray(row)&&row.every(Number.isSafeInteger),"noninteger row");
      const w=row.at(-1);
      require(w>0&&w<=1000000,"weight out of range");
      let cap,positions;
      if(row[0]===0) {
        require(row.length===3&&row[1]>=0&&row[1]<45&&live.has(45+row[1]),"invalid unit");
        cap=1;positions=[45+row[1]];
      } else {
        const [,a,d,n]=row;
        require(row[0]===1&&row.length===5&&a>=0&&d>0&&n>=1&&n<=maximumWindow&&a+(n-1)*d<90,"invalid affine interval");
        const sites=Array.from({length:n},(_,j)=>a+j*d);
        cap=capacities[n]-sites.filter(x=>positive.has(x)).length;
        require(cap>=0,"use a conflict terminal for an overfull interval");
        positions=sites.filter(x=>live.has(x));
        stats.largestWindow=Math.max(stats.largestWindow,n);
      }
      for(const x of positions){coefficients[x]+=w;require(coefficients[x]<=10000000,"coefficient overflow");}
      numerator+=cap*w;stats.rows++;
    }
    require(numerator===expected&&Number.isSafeInteger(numerator),"numerator mismatch");
    for(const x of live)require(coefficients[x]>=1000,"right site does not have weight 1000");
    const knownRight=positive.size-left.size;
    require(knownRight+Math.floor(numerator/1000)<=target,"cover does not imply requested bound");
  }
  visit(certificate,new Set(left),new Set(),0);
  return stats;
}

module.exports={verifyPacked};
