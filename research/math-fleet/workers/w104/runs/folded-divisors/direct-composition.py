def multiply(a,b):
    v=0
    while b:
        k=b&-b;v^=a<<(k.bit_length()-1);b^=k
    return v
def difference(d):
    # (X+1)^d+X^d via support expansion
    a=1;b=d
    while b:
        k=b&-b;a^=a<<k;b-=k
    return a^(1<<d)
F=difference(13);limit=6000
pw=[1]
while (len(pw)-1)*12<=limit:
    pw.append(multiply(pw[-1],F))
def inside(d):
    a=difference(d)
    while a:
        j=a.bit_length()-1
        if j%12:return False
        a^=pw[j//12]
    return True
def closed_form(d):
    odd=d//(d&-d)
    word=hex(odd)[2:]
    return odd==1 or (word[-1]=="d" and all(c=="c" for c in word[:-1]))
for d in range(1,limit+1):
    assert inside(d)==closed_form(d),d
print("All",limit,"direct compositions agree.")
