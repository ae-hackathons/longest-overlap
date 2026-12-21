"""Heuristic search for repeatable gadgets. No proof relies on a search result."""
from itertools import combinations
from functools import cache, lru_cache
def ov(w,v):
 for k in range(len(w),0,-1):
  if w[-k:]==v[:k]:return k
 return 0
def canon(s):return min(s[i:]+s[:i] for i in range(len(s)))
@cache
def roots(u,k):
 return tuple((u*k)[i:i+k-1] for i in range(len(u)))
def compatible(C,k):
 E=[(a*k)[i:i+k] for a in C for i in range(len(a))]
 if len(E)!=len(set(E)):return False
 reached=set(roots(C[0],k))
 for _ in C:
  for a in C:
   if reached.intersection(roots(a,k)):reached.update(roots(a,k))
 return all(roots(a,k)[0] in reached for a in C)
@cache
def A(x,y):return ov(x,y)
def tr(W,d):
 return [''.join(d[a] for a in w) for w in W]
@lru_cache(maxsize=200000)
def feas(T,g,F=''):
 if g<0:return False
 mx=max((A(x[1],y[0]) for x in T for y in T if x!=y),default=0)
 if mx>g:return False
 if F and any(A(x[1],mark(y[0],F))>mx for x in T for y in T):return False
 if not mx:return True
 if g<1:return False
 for x in T:
  for y in T:
   if x!=y and A(x[1],y[0])==mx:
    if feas(tuple(sorted([(x[0],y[1])]+[z for z in T if z!=x and z!=y])),g-mx,F):return True
 return False
@cache
def mark(t,F):return ''.join(i if i in F else '!' for i in t)
import sys
def make(W,k,l,z):
 # Attach period k to W[l] at its vertex z, using minimal additional equalities.
 v=roots(W[l],8)[z]
 if k>=8:
  w=W+[v+''.join(chr(max(map(ord,''.join(W)))+i) for i in range(1,k-6))]
 else:
  w=W+[v[:k]]
  for i in range(7-k):
   h=roots(w[l],8)[z]
   if h[i]!=h[i+k]:w=[s.replace(h[i+k],h[i]) for s in w]
 if not compatible(w,8):return
 return w
@cache
def canonword(W):
 t=''.join(W);d={k:chr(i+65) for i,k in enumerate(dict.fromkeys(t))}
 return tuple(tr(W,d))
def solve(W,lim):
 # find a seven-letter root which can stay fixed across copies
 seen=set()
 for u in W:
  if len(u)<8:continue
  for hub in roots(u,8):
   F=''.join(sorted(set(hub)))
   if F in seen or any(set(w)<=set(F) for w in W):continue
   seen.add(F)
   R=[sorted(set(t for t in roots(w,8) if A(t,mark(t,F))<=lim)) for w in W]
   R.sort(key=len)
   def check(P,r):
    if not r:
     if feas(tuple((z,z) for z in P),lim,F):print("FOUND",W,P,hub,lim,flush=True);exit()
     return
    for x in r[0]:
     if x in P:continue
     if any(A(x,t)>lim or A(t,x)>lim for t in P):continue
     # Ledger necessary sum >= twice maximum-weight disjoint conflicts /2.
     if len(P)>=2 and penalty(P+[x])>2*lim:continue
     check(P+[x],r[1:])
   check([],R)
def penalty(p):
 if len(p)<=1:return 0
 x=p[0]
 return max(penalty(p[1:]),max(A(x,t)+A(t,x)+penalty([i for i in p[1:] if i!=t]) for t in p[1:]))
def search(n):
 # root long, each next attaches to any previous node. order siblings by length.
 import time
 data=set()
 def grow(W,at):
  if len(W)==n:
   lim=(84*n-13*sum(map(len,W))-1)//12
   if lim<0:return
   v=canonword(tuple(map(canon,W)))
   if v in data:return
   data.add(v)
   if len(data)%10000==0:print(len(data),flush=True)
   solve(W,lim)
   return
  for i in range(at[-1],len(W)):
   k0=len(W[-1]) if i==at[-1] and len(W)>1 else 1
   for k in range(k0,min(13,(84*n-1)//13-sum(map(len,W))-(n-len(W)-1))+1):
    if k<=7 and i==0 and k<4 and len(W[0])==8:continue
    if k<=7 and len(W[i])<=7 and k+len(W[i])<=8:continue
    if k==len(W[i])<8:continue
    for z in range(len(W[i])):
     w=make(W,k,i,z)
     if w:
      if any(set(s)<=set(w[0][:7]) for s in w):continue
      grow(w,at+[i])
 for p in range(8,14):
  grow(['ABCDEFGHIJKLM'[:p]],[0])
  print('finished',n,p,len(data),flush=True)
if __name__=='__main__':search(int(sys.argv[1]))
