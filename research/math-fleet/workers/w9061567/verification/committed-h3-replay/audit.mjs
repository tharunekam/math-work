export function audit(source) {
  const need = (ok, message) => { if (!ok) throw Error(message) }
  function numbers(name) {
    const parts = [...source.matchAll(new RegExp("^def " + name + "(\\d+) : Array Nat := #\\[([^\\]]*)\\]", "gm"))]
    const values = []
    parts.forEach((m, i) => {
      need(Number(m[1]) === i, "Missing numeric page " + name + i)
      values.push(...m[2].split(",").map(w => BigInt(w.trim())))
    })
    const size = name === "pair" ? 64 : 128
    need(parts.every((p,i)=>i===parts.length-1||p[2].split(",").length===size), "Wrong numeric page size")
    function select(lo, hi) {
      if (hi-lo === 1) return name + lo
      const mid = Math.floor((lo+hi)/2)
      return "(if i < " + mid*size + " then " + select(lo,mid) + " else " + select(mid,hi) + ")"
    }
    const expected = "def " + name + "Read (i : Nat) : Nat := (" + select(0,parts.length) + ").getD (i % " + size + ") 0"
    need(source.split("\n").includes(expected), "Numeric page reader mismatch: " + name)
    return values
  }
  const physical = source.match(/def physical : Array Nat := #\[([^\]]+)\]/)[1].split(",").map(Number)
  const kernelDecoder = "def unroll (w : Nat) : Nat → Nat → List Nat\n  | 0, _ => []\n  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))\ndef expand : Nat → Nat → List Nat → List Nat\n  | 0, t, tail => t :: tail\n  | n+1, t, tail =>\n    if t < 6179 then t :: tail else\n    let k := t - 6179\n    let p := pairRead (k / 16) >>> (28 * (k % 16))\n    expand n (p % 16384) (expand n ((p >>> 14) % 16384) tail)\ndef db (i : Nat) := unroll 11 42 (litRead i)\ndef hints (i : Nat) := (unroll 14 77 (reasonRead (i - 3539))).foldr (expand 6) []\n"
  need(source.includes(kernelDecoder), "Unexpected numeric decoder")
  const raw = numbers("lit"), reasons = numbers("reason"), pairs = numbers("pair")
  need(raw.length === 6180 && reasons.length === 2641 && physical.length === 560, "Wrong table dimensions")
  need(new Set(physical).size === physical.length, "Duplicate physical atom")
  function unpack(x, width, fuel) {
    const out = [], w = BigInt(width), mask = (1n << w) - 1n
    while (x > 1n && out.length < fuel) {
      out.push(Number(x & mask))
      x >>= w
    }
    need(x === 1n, "Incorrect sentinel or insufficient decoding fuel")
    return out
  }
  const rows = raw.map(x => unpack(x, 11, 42))
  need(rows.every(r=>r.every(v=>v>=0&&v<2*physical.length)), "Literal outside dense physical atom range")
  const known = new Map(), types = {}, boundary = 3539
  const atom = (a,b,c) => 256*a+16*b+c
  const aux = (k,a,b) => 4096+atom(k,a,b)
  const literal = (p,s) => 2*p+Number(s)
  const add = (tag,ls) => known.set(ls.join(","), tag)
  function choose(k, visit, start=0, list=[]) {
    if (list.length === k) { visit(list); return }
    for (let x=start; x<=16-k+list.length; x++) choose(k, visit, x+1, [...list,x])
  }
  choose(2, ([a,b]) => {
    add("joined44",[literal(aux(3,a,b),0),literal(aux(2,a,b),0)])
    add("joined35",[literal(aux(1,a,b),0),literal(aux(4,a,b),0)])
  })
  choose(3, ([a,b,c]) => {
    add("end3True",[literal(atom(a,b,c),0),literal(aux(1,a,c),1)])
  })
  choose(4, ([a,b,c,d]) => {
    const p=[atom(a,b,c),atom(a,b,d),atom(a,c,d),atom(b,c,d)]
    for (const [i,j,k] of [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]) {
      for (const bit of [0,1]) add("packet",[literal(p[i],1-bit),literal(p[j],bit),literal(p[k],1-bit)])
    }
    add("end4True",[literal(p[0],0),literal(p[3],0),literal(aux(3,a,d),1)])
    add("end4False",[literal(p[0],1),literal(p[3],1),literal(aux(2,a,d),1)])
  })
  choose(5, ([a,b,c,d,e]) => {
    const p=[atom(a,b,c),atom(b,c,d),atom(c,d,e)]
    add("noTrue5",p.map(y=>literal(y,0)))
    add("end5False",[...p.map(y=>literal(y,1)),literal(aux(4,a,e),1)])
  })
  choose(6, ([a,b,c,d,e,f]) => {
    add("noFalse6",[atom(a,b,c),atom(b,c,d),atom(c,d,e),atom(d,e,f)].map(y=>literal(y,1)))
  })
  const pins=[[6,7,8,1],[7,8,9,1],[5,6,7,0],[8,9,10,0],[2,3,4,0],[11,12,13,1],[7,8,10,0],[4,5,6,1]]
  for(const [a,b,c,v] of pins) add("unit",[literal(atom(a,b,c),v)])
  const expectedUnits = "def units : List W40Rules.Unit := [" + pins.map(([a,b,c,v])=>"(("+[a,b,c].join(",")+"),"+(v?"true":"false")+")").join(",") + "]"
  need(source.split("\n").includes(expectedUnits), "Source units differ from the enrolled statement")
  need(new Set(rows.slice(0,boundary).map(r=>r.join(","))).size===boundary, "Repeated retained input row")
  for(let i=0;i<boundary;i++) {
    const clause = rows[i].map(l=>literal(physical[Math.floor(l/2)],l%2))
    const tag=known.get(clause.join(","))
    need(tag, "Unjustified geometric row " + i)
    types[tag]=(types[tag]||0)+1
  }
  let hintCount=0, maxHints=0, trailingHints=0
  function expand(tok,depth,out) {
    if(depth===0 || tok<6179) {out.push(tok);return}
    const k=tok-6179
    need(k>=0 && Math.floor(k/16)<pairs.length, "Unknown dictionary pair")
    const pair=pairs[Math.floor(k/16)] >> BigInt(28*(k%16))
    expand(Number(pair&16383n),depth-1,out)
    expand(Number((pair>>14n)&16383n),depth-1,out)
  }
  for (let i=boundary;i<rows.length;i++) {
    const hints=[]
    for(const t of unpack(reasons[i-boundary],14,77)) expand(t,6,hints)
    const forbidden=new Set(rows[i])
    let conflict=false
    for(let j=0;j<hints.length;j++) {
      const h=hints[j]
      need(h>=0 && h<i,"Forward or invalid reason in row "+i)
      const free=rows[h].filter(v=>!forbidden.has(v))
      if(free.length===0) {conflict=true; trailingHints+=hints.length-j-1; break}
      need(free.length===1,"Non-unit reason in row "+i)
      forbidden.add(free[0]^1)
    }
    need(conflict,"No conflict in row "+i)
    hintCount+=hints.length; maxHints=Math.max(maxHints,hints.length)
  }
  need(rows.at(-1).length===0,"Terminal clause nonempty")
  return {physicalAtoms:physical.length,geometricRulesInFullInstance:known.size,
    checkedGeometricRows:boundary,byGeometricRule:types,derivedRows:rows.length-boundary,
    totalPositiveHints:hintCount,maxHintsPerInference:maxHints,unusedTrailingHints:trailingHints,
    finalEmptyClauseIndex:rows.length-1}
}

if (process.argv[1] && (await import("node:url")).pathToFileURL(process.argv[1]).href === import.meta.url) {
  const {readFileSync} = await import("node:fs")
  const {createHash} = await import("node:crypto")
  const input = readFileSync(process.argv[2])
  const digest = createHash("sha256").update(input).digest("hex")
  if (digest !== "7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f") throw Error("Unexpected proof digest " + digest)
  console.log(JSON.stringify(audit(input.toString("utf8")), null, 2))
}
