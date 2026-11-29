import json, sys
try:
    d = json.load(open(sys.argv[1]))
except Exception as e:
    print("no verdict json:", e)
    sys.exit(0)
print("VERDICT:", d.get("verdict"), "|", d.get("reason"))
log = d.get("log") or ""
print("LOG TAIL:")
print(log[-6000:])
